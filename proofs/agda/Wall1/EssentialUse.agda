{-# OPTIONS --safe --without-K #-}

module Wall1.EssentialUse where

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import LawV2.SelfContainmentGenerativity using (⊥; ¬_; ⊤; tt)

-- A negative answer must carry a refutation. An undecided check stays
-- open unless some other representative supplies a positive counterexample.
data Check (P : Set) : Set where
  yes : P → Check P
  no : ¬ P → Check P
  pending : Check P

-- A test is a positively witnessed public question together with an
-- operation to delete. A change of presentation transports BOTH. Survives
-- means there is a checked way of posing the question after deletion.
-- It need not be invariant. The relation is supplied by the manifest.
module Orbit {Test : Set} (_≈_ : Test → Test → Set)
             (same : ∀ t → t ≈ t)
             (inverse : ∀ {s t} → s ≈ t → t ≈ s)
             (chain : ∀ {r s t} → r ≈ s → s ≈ t → r ≈ t)
             (Survives : Test → Set) where

  Invariant Sound : (Test → Set) → Set
  Invariant E = ∀ {s t} → s ≈ t → E s → E t
  Sound E = ∀ t → E t → ¬ Survives t

  Must : Test → Set
  Must t = ∀ u → t ≈ u → ¬ Survives u

  invariant : Invariant Must
  invariant st m u tu = m u (chain st tu)

  sound : Sound Must
  sound t m = m t (same t)

  greatest : ∀ {E} → Invariant E → Sound E → ∀ t → E t → Must t
  greatest stable correct t e u tu = correct u (stable tu e)

  -- One positive replay refutes every such activation everywhere in
  -- the class. This direction never searches for all representatives.
  exclude : ∀ {E} → Invariant E → Sound E →
            ∀ {s t} → s ≈ t → Survives s → ¬ E t
  exclude stable correct st w e = correct _ (stable (inverse st) e) w

  -- Finite implementation. Each submitted representative is in the
  -- orbit. Coverage means every possible surviving spelling can be
  -- reduced to a surviving representative, even for an infinite orbit.
  module Scan (t : Test) where
    Rep = Σ Test (λ u → t ≈ u)

    data Found : List Rep → Set where
      at-head : ∀ {u p rs} → Survives u → Found ((u , p) ∷ rs)
      later : ∀ {r rs} → Found rs → Found (r ∷ rs)

    Coverage : List Rep → Set
    Coverage rs = ∀ u → t ≈ u → Survives u → Found rs

    scan : (rs : List Rep) → (∀ u → Check (Survives u)) → Check (Found rs)
    scan [] test = no (λ ())
    scan ((u , p) ∷ rs) test with test u | scan rs test
    ... | yes hit | _ = yes (at-head hit)
    ... | _ | yes hit = yes (later hit)
    ... | no head | no tail = no (λ { (at-head w) → head w ; (later w) → tail w })
    ... | _ | _ = pending

    excludes : ∀ {rs} → Found rs → ¬ Must t
    excludes (at-head {u} {p} w) m = m u p w
    excludes (later w) = excludes w

    decide : (rs : List Rep) → (∀ u → Check (Survives u)) →
             Check (Coverage rs) → Check (Must t)
    decide rs test cover with scan rs test
    ... | yes w = no (excludes w)
    ... | pending = pending
    ... | no absent with cover
    ...   | yes complete = yes (λ u p w → absent (complete u p w))
    ...   | _ = pending

-- A small derivation of the registered B3 client judgments. Only
-- products with the sealed owner as domain occur, hence its level is 0.
-- Context extension, substitution, variables and sort formation are
-- trusted infrastructure in this test. No product/sum eta or cumulativity.
module B3 where
  data Op : Set where
    form apply sum : Nat → Nat → Op
    other : Nat → Op

  data Tm : Set where
    owner point : Tm
    U v : Nat → Tm
    pi : Tm → Tm
    app : Tm → Tm → Tm

  -- De Bruijn indices, newest entry first. pi binds one owner variable.
  keep : (Nat → Nat) → Nat → Nat
  keep ρ zero = zero
  keep ρ (suc n) = suc (ρ n)

  rename : (Nat → Nat) → Tm → Tm
  rename ρ owner = owner
  rename ρ point = point
  rename ρ (U n) = U n
  rename ρ (v n) = v (ρ n)
  rename ρ (pi b) = pi (rename (keep ρ) b)
  rename ρ (app f a) = app (rename ρ f) (rename ρ a)

  lift : (Nat → Tm) → Nat → Tm
  lift σ zero = v zero
  lift σ (suc n) = rename suc (σ n)

  sub : (Nat → Tm) → Tm → Tm
  sub σ owner = owner
  sub σ point = point
  sub σ (U n) = U n
  sub σ (v n) = σ n
  sub σ (pi b) = pi (sub (lift σ) b)
  sub σ (app f a) = app (sub σ f) (sub σ a)

  plug : Tm → Nat → Tm
  plug x zero = x
  plug x (suc n) = v n

  data Lookup : List Tm → Nat → Tm → Set where
    here : ∀ {Γ A} → Lookup (A ∷ Γ) 0 (rename suc A)
    there : ∀ {Γ n A B} → Lookup Γ n A → Lookup (B ∷ Γ) (suc n) (rename suc A)

  module _ (allow : Op → Set) where
    data Has (Γ : List Tm) : Tm → Tm → Set where
      owner-kind : Has Γ owner (U 0)
      atom : Has Γ point owner
      sort : ∀ {i} → Has Γ (U i) (U (suc i))
      var : ∀ {n A} → Lookup Γ n A → Has Γ (v n) A
      prod : ∀ {B j} → allow (form 0 j) → Has (owner ∷ Γ) B (U j) →
             Has Γ (pi B) (U j)
      elim : ∀ {B j f x} → allow (apply 0 j) → Has (owner ∷ Γ) B (U j) →
             Has Γ f (pi B) → Has Γ x owner → Has Γ (app f x) (sub (plug x) B)

    -- P : (u : owner) → U₀, b : P point, f : (u : owner) → P u.
    -- Posing the requested computation only types the two sides. Its
    -- verification with a shared filler is a separate discharge obligation.
    record Posed : Set where
      Γ = app (v 0) point ∷ pi (U 0) ∷ []
      M = pi (app (v 2) (v 0))
      Δ = M ∷ Γ
      field
        family : Has [] (pi (U 0)) (U 1)
        datum : Has (pi (U 0) ∷ []) (app (v 0) point) (U 0)
        use : Has Γ M (U 0)
        lhs : Has Δ (app (v 0) point) (app (v 2) point)
        rhs : Has Δ (v 1) (app (v 2) point)

  data Support : Op → Set where
    f₀ : Support (form 0 0)
    f₁ : Support (form 0 1)
    a₀ : Support (apply 0 0)
    a₁ : Support (apply 0 1)

  pose : {allow : Op → Set} → (∀ {o} → Support o → allow o) → Posed allow
  pose ok = record
    { family = prod (ok f₁) sort
    ; datum = elim (ok a₁) sort (var here) atom
    ; use = prod (ok f₀) (elim (ok a₁) sort (var (there (there here))) (var here))
    ; lhs = elim (ok a₀)
        (elim (ok a₁) sort (var (there (there (there here)))) (var here))
        (var here) atom
    ; rhs = var (there here)
    }

  -- In this small syntax the four permissions are also necessary. This
  -- converse need not survive extension of the grammar or the quotient.
  private
    family-elim : ∀ {allow A} →
      Has allow (pi (U 0) ∷ []) (app (v 0) point) A → allow (apply 0 1)
    family-elim (elim ok sort (var here) atom) = ok

    extended : List Tm
    extended = pi (app (v 2) (v 0)) ∷ app (v 0) point ∷ pi (U 0) ∷ []

    family-type : ∀ {A} → Lookup (owner ∷ extended) 3 A → A ≡ pi (U 0)
    family-type (there (there (there here))) = refl

    fiber-type : ∀ {allow A} →
      Has allow (owner ∷ extended) (app (v 3) (v 0)) A → A ≡ U 0
    fiber-type (elim _ _ (var p) _) with family-type p
    ... | refl = refl

    section-elim : ∀ {allow A} →
      Has allow extended (app (v 0) point) A → allow (apply 0 0)
    section-elim (elim ok fiber (var here) atom) with fiber-type fiber
    ... | refl = ok

  requires : {allow : Op → Set} → Posed allow → ∀ {o} → Support o → allow o
  requires w f₀ with Posed.use w
  ... | prod ok _ = ok
  requires w f₁ with Posed.family w
  ... | prod ok _ = ok
  requires w a₀ = section-elim (Posed.lhs w)
  requires w a₁ = family-elim (Posed.datum w)

  Survives : Op → Set
  Survives c = Posed (λ o → ¬ (o ≡ c))

  inside : ∀ {c} → Support c → ¬ Survives c
  inside s w = requires w s refl

  outside : ∀ {c} → ¬ Support c → Survives c
  outside absent = pose (λ s → λ { refl → absent s })

  without-sum : ∀ i j → Survives (sum i j)
  without-sum i j = outside (λ ())

  without-higher-former : ∀ j → Survives (form 0 (suc (suc j)))
  without-higher-former j = outside (λ ())

  without-higher-application : ∀ j → Survives (apply 0 (suc (suc j)))
  without-higher-application j = outside (λ ())

  -- Executable deletion test for just this grammar, by proof inversion.
  test : ∀ c → Check (Survives c)
  test (form 0 0) = no (inside f₀)
  test (form 0 1) = no (inside f₁)
  test (form 0 (suc (suc j))) = yes (without-higher-former j)
  test (form (suc i) j) = yes (outside (λ ()))
  test (apply 0 0) = no (inside a₀)
  test (apply 0 1) = no (inside a₁)
  test (apply 0 (suc (suc j))) = yes (without-higher-application j)
  test (apply (suc i) j) = yes (outside (λ ()))
  test (sum i j) = yes (without-sum i j)
  test (other _) = yes (outside (λ ()))

  -- Reduction checks for a single spelling. An incomplete orbit cannot
  -- establish necessity even if local indispensability is proved.
  private
    module Local = Orbit {Op} _≡_ (λ _ → refl) (λ { refl → refl })
                         (λ { refl refl → refl }) Survives

    check : ∀ c → Check (Local.Scan.Coverage c ((c , refl) ∷ [])) → Check (Local.Must c)
    check c = Local.Scan.decide c ((c , refl) ∷ []) test

    incomplete : check (form 0 1) pending ≡ pending
    incomplete = refl

    is-no is-yes : ∀ {A} → Check A → Set
    is-no (no _) = ⊤
    is-no _ = ⊥
    is-yes (yes _) = ⊤
    is-yes _ = ⊥

    one-replay : ∀ i j → is-no (check (sum i j) pending)
    one-replay i j = tt

    complete : is-yes (check (apply 0 0) (yes (λ { _ refl w → Local.Scan.at-head w })))
    complete = tt

-- The host may have arbitrarily many alternative spellings and extra
-- typing rules. Only translation of one successful replay is required.
-- The bridge is a hypothesis, not an assertion of Rust kernel adequacy.
module Bound {Test : Set} (_≈_ : Test → Test → Set)
             (same : ∀ t → t ≈ t)
             (inverse : ∀ {s t} → s ≈ t → t ≈ s)
             (chain : ∀ {r s t} → r ≈ s → s ≈ t → r ≈ t)
             (Survives : Test → Set)
             (client : B3.Op → Test)
             (replay : ∀ c → B3.Survives c → Survives (client c)) where

  open Orbit _≈_ same inverse chain Survives

  b3-bound : ∀ {E} → Invariant E → Sound E →
             ∀ {c t} → client c ≈ t → ¬ B3.Support c → ¬ E t
  b3-bound stable correct {c} eq absent =
    exclude stable correct eq (replay c (B3.outside absent))

  no-direct-sum : ∀ {E} → Invariant E → Sound E →
                  ∀ {i j t} → client (B3.sum i j) ≈ t → ¬ E t
  no-direct-sum stable correct {i} {j} eq =
    b3-bound stable correct {c = B3.sum i j} eq (λ ())
