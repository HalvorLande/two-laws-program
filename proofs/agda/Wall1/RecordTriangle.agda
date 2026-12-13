{-# OPTIONS --safe --without-K #-}

module Wall1.RecordTriangle where

open import Agda.Builtin.Equality using (_≡_; refl)
import Agda.Builtin.Nat
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.SelfContainmentGenerativity
  using (⊥; ⊥-elim; ⊤; tt; ¬_; _×_; _,_; _⊎_; inl; inr;
         sym; trans; cong; Injective; Iso)
open Iso
open import Wall1.Marginal using (Dec; Member; here; there)
open import Wall1.PublicProfiles using (module Match)
import Wall1.OverlapCycle as Cycle
import Wall1.SnapshotExchange as Snap
open import Wall1.Commitment using (System; Strict; module Reach)
open System

-- Actual rows are assignments to two ordered roles. The two retained
-- tokens must each occur once. There is optionally a dormant row.
-- This is an explicit domain of clients, not a ban on contractions in
-- the ambient type theory. No edge function is part of a row.
module Layout {X : Set} (r s : X) (ne : ¬ (r ≡ s)) where

  data Role : Set where earlier later : Role
  value : Role → X
  value earlier = r
  value later = s

  unique : Injective value
  unique {earlier} {earlier} p = refl
  unique {earlier} {later} p = ⊥-elim (ne p)
  unique {later} {earlier} p = ⊥-elim (ne (sym p))
  unique {later} {later} p = refl

  other : Role → Role
  other earlier = later
  other later = earlier

  -- Faithful use of both records determines the second position
  -- after fixing the first. No arbitrary matching is chosen here.
  complement : ∀ i j → ¬ (value i ≡ value j) → j ≡ other i
  complement earlier earlier p = ⊥-elim (p refl)
  complement earlier later p = refl
  complement later earlier p = refl
  complement later later p = ⊥-elim (p refl)

  -- Control: allowing contraction makes projection to the shared
  -- port ambiguous. Arbitrary orders give a different problem.
  unrestricted : ¬ (Injective (_×_.proj₁ {A = Role} {B = Role}))
  unrestricted inj = ne (cong (λ a → value (_×_.proj₂ a))
    (inj {earlier , earlier} {earlier , later} refl))

  -- P is empty in the minimal case. A single occupant can be added
  -- to exhibit one globally consistent record alongside moving uses.
  module Local (P : Set) (catalog : List P) (complete : ∀ i → Member i catalog)
               (eq : ∀ i j → Dec (_≡_ {A = P} i j)) where
    data Row : Set where
      still : P → Row
      use : Role → Row

    Key = P ⊎ X

    incoming outgoing : Row → Key
    incoming (still p) = inl p
    incoming (use i) = inr (value i)
    outgoing (still p) = inl p
    outgoing (use i) = inr (value (other i))

    apart : ¬ (_≡_ {A = Key} (inr r) (inr s))
    apart e = ne (extract e)
      where
      extract : ∀ {a b} → _≡_ {A = Key} (inr a) (inr b) → a ≡ b
      extract refl = refl

    in-sep : Injective incoming
    in-sep {still p} {still .p} refl = refl
    in-sep {use earlier} {use earlier} _ = refl
    in-sep {use later} {use later} _ = refl
    in-sep {use earlier} {use later} e = ⊥-elim (apart e)
    in-sep {use later} {use earlier} e = ⊥-elim (apart (sym e))

    out-sep : Injective outgoing
    out-sep {still p} {still .p} refl = refl
    out-sep {use earlier} {use earlier} _ = refl
    out-sep {use later} {use later} _ = refl
    out-sep {use earlier} {use later} e = ⊥-elim (apart (sym e))
    out-sep {use later} {use earlier} e = ⊥-elim (apart e)

    collect : List P → List Row
    collect [] = use earlier ∷ use later ∷ []
    collect (p ∷ ps) = still p ∷ collect ps

    member : ∀ {p ps} → Member p ps → Member (still p) (collect ps)
    member here = here
    member (there m) = there (member m)

    present : ∀ ps i → Member (use i) (collect ps)
    present [] earlier = here
    present [] later = there here
    present (p ∷ ps) i = there (present ps i)

    covers : ∀ i → Member i (collect catalog)
    covers (still p) = member (complete p)
    covers (use i) = present catalog i

    -- Joint impossibilities transfer because each boundary admits
    -- precisely the same tokens. No matching of recipient rows is given.
    forward : Match.Denials outgoing incoming
    forward k n (still p) e = n (still p) e
    forward k n (use earlier) e = n (use later) e
    forward k n (use later) e = n (use earlier) e

    backward : Match.Denials incoming outgoing
    backward k n (still p) e = n (still p) e
    backward k n (use earlier) e = n (use later) e
    backward k n (use later) e = n (use earlier) e

    compare : ∀ a b → Dec (incoming b ≡ outgoing a)
    compare (still p) (still q) with eq q p
    ... | inl refl = inl refl
    ... | inr n = inr (λ { refl → n refl })
    compare (still p) (use i) = inr (λ ())
    compare (use i) (still p) = inr (λ ())
    compare (use earlier) (use later) = inl refl
    compare (use later) (use earlier) = inl refl
    compare (use earlier) (use earlier) = inr apart
    compare (use later) (use later) = inr (λ e → apart (sym e))

    opposite : ∀ a b → Dec (outgoing b ≡ incoming a)
    opposite a b with compare b a
    ... | inl p = inl (sym p)
    ... | inr n = inr (λ e → n (sym e))

    -- The two directions are found by independent finite searches.
    f = Match.scan outgoing incoming (collect catalog) covers compare forward
    g = Match.scan incoming outgoing (collect catalog) covers opposite backward

    -- Sites are the pairs (i,j), (j,k), (k,i). The only condition
    -- on an edge is equality of the value at its common argument.
    module Net = Cycle.Cycle outgoing incoming outgoing incoming outgoing incoming
      out-sep in-sep out-sep in-sep out-sep in-sep f g f g f g

    -- Refute a global extension directly from the three shared
    -- coordinates, independently of order of enumeration or search.
    impossible : (i : Role) → ¬ Net.Triple (use i)
    impossible earlier (b , c , ab , bc , ca) with in-sep {b} {use later} ab | out-sep {c} {use later} ca
    ... | refl | refl = apart (sym bc)
    impossible later (b , c , ab , bc , ca) with in-sep {b} {use earlier} ab | out-sep {c} {use earlier} ca
    ... | refl | refl = apart bc

    anchor : (p : P) → Net.Triple (still p)
    anchor p = still p , still p , refl , refl , refl

    fixed : (p : P) → Net.AllReturns (still p)
    fixed p = Net.harmless (still p) (anchor p)

    moving : ∀ i → ¬ (to Net.loop (use i) ≡ use i)
    moving i = Net.moved (use i) (impossible i)

    split : ∀ i → Net.Menu.Split (use i)
    split i = Net.split (use i) (impossible i)

    diagram = Net.diagram (use earlier) (impossible earlier)

    no-common-chart : Net.Chart → ⊥
    no-common-chart h = impossible earlier (Net.chart-triples h (use earlier))

  module Active = Local ⊥ [] (λ ()) (λ ())
  module WithIdle = Local ⊤ (tt ∷ []) (λ _ → here) (λ { tt tt → inl refl })

-- Source the two tokens at ONE history. Their origin labels can be
-- used at the metalevel without decidability of equality of all facts.
-- Requiring them to be reusable at public ports is an extra premise.
module History (S : System) (strict : Strict S) {n m} {h k l : H S}
               (t : Reach.Steps S (Agda.Builtin.Nat.suc n) h k)
               (u : Reach.Steps S (Agda.Builtin.Nat.suc m) k l) where
  module B = Snap.Births S strict t u
  module Provenance = Layout (fst B.early) (fst B.late) B.distinct-facts

  module Export {X : Set} (emit : Snap.Record S l → X)
                (visible : ¬ (emit B.early ≡ emit B.late)) =
    Layout (emit B.early) (emit B.late) visible
