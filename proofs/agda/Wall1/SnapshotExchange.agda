{-# OPTIONS --safe --without-K #-}

module Wall1.SnapshotExchange where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; suc)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.SelfContainmentGenerativity
  using (¬_; ⊥-elim; _×_; _,_; _⊎_; inl; inr; sym; trans; cong; subst; Iso; iso-to-inj)
open import Wall1.Commitment using (System; Strict; Recoding; module Reach)
open import Wall1.Reconciliation using (identity; _then_; module Pair)
open System
open Reach using (Steps; persist)
open Iso
open _×_ using (proj₁; proj₂)

-- One strict transition separates snapshots if a projected record can
-- still answer the one question that changed. Storing old snapshots is
-- an additional capability.
module Snapshot (S : System) (strict : Strict S) {n : Nat} {h k : H S}
                (t : Steps S (suc n) h k) where
  q : Fact S
  q = fst (Reach.new strict t)

  different : ¬ (h ≡ k)
  different = Reach.distinct strict t

  projected : {X : Set} (save : H S → X) (read : X → Set) →
              (Holds S k q → read (save k)) → (read (save h) → Holds S h q) →
              ¬ (save h ≡ save k)
  projected save read yes no p =
    proj₂ (snd fresh) (no (subst read (sym p) (yes (proj₁ (snd fresh)))))
    where fresh = Reach.new strict t

-- Two nonempty strict traces give two retained records at ONE final
-- history. We do not need a stored copy of either predecessor state.
Record : (S : System) → H S → Set
Record S l = Σ (Fact S) (Holds S l)

module Births (S : System) (strict : Strict S) {n m : Nat} {h k l : H S}
              (t : Steps S (suc n) h k) (u : Steps S (suc m) k l) where
  private
    first = Reach.new strict t
    second = Reach.new strict u

  early late : Record S l
  early = fst first , persist u (fst first) (proj₁ (snd first))
  late = fst second , proj₁ (snd second)

  at-middle : Record S l → Set
  at-middle r = Holds S k (fst r)

  was : at-middle early
  was = proj₁ (snd first)

  new : ¬ at-middle late
  new = proj₂ (snd second)

  distinct-facts : ¬ (fst early ≡ fst late)
  distinct-facts eq = new (subst (Holds S k) eq was)

  distinct : ¬ (early ≡ late)
  distinct eq = distinct-facts (cong fst eq)

  -- This is one sufficient way to show that a chosen public export
  -- preserves the distinction. It does not require all facts to be
  -- public, nor all proofs about an old fact to be interchangeable.
  projected : {X : Set} (emit : Record S l → X) (read : X → Set) →
              (at-middle early → read (emit early)) →
              (read (emit late) → at-middle late) →
              ¬ (emit early ≡ emit late)
  projected emit read yes no p = new (no (subst read p (yes was)))

  -- A recoding carries the selected witnesses along. Their temporal
  -- distinction survives. Rerunning an arbitrary witness selector
  -- need not pick these very same facts.
  module Across {T : System} (e : Recoding S T) where
    open Recoding
    image : Record S l → Record T (to (state e) l)
    image (q , proof) = to (facts e) q , preserve e l q proof

    before : Holds T (to (state e) k) (fst (image early))
    before = preserve e k (fst early) was

    absent : ¬ Holds T (to (state e) k) (fst (image late))
    absent p = new (reflect e k (fst late) p)

    apart : ¬ (fst (image early) ≡ fst (image late))
    apart p = absent (subst (Holds T (to (state e) k)) p before)

private
  pair-path : {X : Set} {a b c d : X} → a ≡ b → c ≡ d →
              _≡_ {A = X × X} (a , c) (b , d)
  pair-path refl refl = refl

swap : {X : Set} → Iso (X × X) (X × X)
to swap (a , b) = b , a
from swap (a , b) = b , a
to-from swap _ = refl
from-to swap _ = refl

both : {X Y : Set} → Iso X Y → Iso (X × X) (Y × Y)
to (both f) (a , b) = to f a , to f b
from (both f) (a , b) = from f a , from f b
to-from (both f) (a , b) = pair-path (to-from f a) (to-from f b)
from-to (both f) (a , b) = pair-path (from-to f a) (from-to f b)

-- A finite program can actively permute its two reusable arguments
-- before sending each through the same bridge. No inverse transition,
-- second primitive bridge or named target address appears here.
data Code : Set where
  copy : Code
  exchange : Code → Code

module Programs {X Y : Set} (f : Iso X Y) (r s : X) (apart : ¬ (r ≡ s)) where
  open Pair (X × X) (Y × Y)

  x : X × X
  x = r , s
  y : Y × Y
  y = to f r , to f s

  run : Code → Link
  run copy = both f
  run (exchange c) = swap then run c

  straight crossed : Link
  straight = run copy
  crossed = run (exchange copy)

  -- Only actions of these programs, up to pointwise equality.
  allow : Y × Y → Link → Set
  allow _ g = Σ Code (λ c → Pointwise (run c) g)

  module A = Policy.At allow x y

  miss : ¬ Hit x y crossed
  miss p = apart (iso-to-inj f (sym (cong proj₁ p)))

  comparisons : A.Split
  comparisons = A.split
    (straight , copy , (λ _ → refl)) (crossed , exchange copy , (λ _ → refl))
    refl miss

  forms : (c : Code) → Pointwise (run c) straight ⊎ Pointwise (run c) crossed
  forms copy = inl (λ _ → refl)
  forms (exchange c) with forms c
  ... | inl p = inr (λ z → p (to swap z))
  ... | inr p = inl (λ z → p (to swap z))

  -- The same split is forced for any permission rule closed under
  -- this preprocessing, even if it only allows literal code outputs.
  module Closed (admit : Y × Y → Link → Set) (start : admit y straight)
                (pre : (g : Link) → admit y g → admit y (swap then g)) where
    module B = Policy.At admit x y

    generated : (c : Code) → admit y (run c)
    generated copy = start
    generated (exchange c) = pre (run c) (generated c)

    forced : B.Split
    forced = B.split (straight , start) (crossed , pre straight start) refl miss

  -- Sharp converse within this generated fragment. With the first
  -- program available and a rule respecting pointwise equality, the
  -- extra permission required is precisely the active crossed action.
  module Restricted (admit : Y × Y → Link → Set) (start : admit y straight)
                    (inside : ∀ g → admit y g → allow y g)
                    (transfer : ∀ g h → Pointwise g h → admit y g → admit y h) where
    module B = Policy.At admit x y

    sufficient : admit y crossed → B.Split
    sufficient p = B.split (straight , start) (crossed , p) refl miss

    necessary : B.Split → admit y crossed
    necessary d with B.Split.apart d | B.Split.misses d
    ... | g , admitted | no with inside g admitted
    ...   | c , same with forms c
    ...     | inl p = ⊥-elim (no (trans (sym (same x)) (p x)))
    ...     | inr p = transfer g crossed (λ z → trans (sym (same z)) (p z)) admitted

  -- Control 1. Renaming the receiving ports *together* with their
  -- reference record makes the diagrams equivalent. An active swap
  -- keeps the reference y fixed, and the split then distinguishes it.
  renamed : Change x y straight x (to swap y) crossed
  renamed = change identity swap refl refl (λ _ → refl)

  fixed : ¬ Same x y straight crossed
  fixed = A.Split.inequivalent comparisons

  -- Control 2. Exactly the symmetric readouts miss this operation
  -- on every input. Surjectivity of the straight action is used here.
  module Readout {O : Set} (read : Y × Y → O) where
    symmetric : ((p : Y × Y) → read p ≡ read (to swap p)) →
                (z : X × X) → read (to straight z) ≡ read (to crossed z)
    symmetric h z = h (to straight z)

    necessary : ((z : X × X) → read (to straight z) ≡ read (to crossed z)) →
                (p : Y × Y) → read p ≡ read (to swap p)
    necessary h p = trans (sym (cong read (to-from straight p)))
      (trans (h (from straight p))
        (cong (λ z → read (to swap z)) (to-from straight p)))

  -- Control 3. Both programs cannot preserve a fixed first-port
  -- contract distinguishing the two copies. The crossed program uses
  -- the old bridge with a different local client.
  module First {O : Set} (source : X → O) (target : Y → O)
               (law : (z : X) → target (to f z) ≡ source z)
               (distinguishes : ¬ (source r ≡ source s)) where
    direct : (z : X × X) → target (proj₁ (to straight z)) ≡ source (proj₁ z)
    direct z = law (proj₁ z)

    changed : ¬ (target (proj₁ (to straight x)) ≡ target (proj₁ (to crossed x)))
    changed p = distinguishes (trans (sym (law r)) (trans p (law s)))

    fails : ¬ (target (proj₁ (to crossed x)) ≡ source (proj₁ x))
    fails p = changed (trans (direct x) (sym p))
