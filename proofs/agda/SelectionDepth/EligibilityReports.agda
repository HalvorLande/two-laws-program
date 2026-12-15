{-# OPTIONS --safe --without-K #-}

module SelectionDepth.EligibilityReports where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Agda.Builtin.Unit using (⊤; tt)
open import SelectionDepth.OutcomeReports
open Logic
open _↔_

-- What changes when every coarse description must carry an eligible
-- subset onto its counterpart? A report can now distinguish two kinds
-- of unmarked outcome. Merging them rules out one of four bit patterns.

Fiber : {X Y : Set} → (X → Bool) → (X → Y) → Y → Set
Fiber {X} e f y = Σ X (λ x → Σ (e x ≡ true) (λ _ → f x ≡ y))

-- On finite carriers a scan decides if two Boolean tests ever both pass.
-- This is used only when coarsening all unmarked outcomes to one bit.
module Enriched (C : Set → Set) (two : C Bool) (three : C Three)
                (eq : ∀ {X} → C X → (x y : X) → Dec (x ≡ y))
                (search : ∀ {X} → C X → (e f : X → Bool) → Dec (Fiber e f true)) where

  open Classification.Tests C two three eq

  record Stage : Set₁ where
    constructor stage
    field
      X : Set
      c : C X
      a : X
      e : X → Bool
      valid : e a ≡ true
  open Stage

  record Map (S T : Stage) : Set where
    field
      f : X S → X T
      onto : Onto f
      mark : f (a S) ≡ a T
      image : ∀ y → Fiber (e S) f y ↔ (e T y ≡ true)
  open Map

  record Report : Set₁ where
    field
      keep : (S : Stage) → X S → Set
      nonempty : ∀ S → Σ (X S) (keep S)
      push : ∀ {S T} (q : Map S T) x → keep S x → keep T (f q x)
      lift : ∀ {S T} (q : Map S T) y → keep T y →
             Σ (X S) (λ x → Σ (keep S x) (λ _ → f q x ≡ y))
  open Report

  Same : Report → Report → Set₁
  Same D E = ∀ S x → keep D S x ↔ keep E S x

  actual eligible possible : Report
  keep actual S x = x ≡ a S
  nonempty actual S = a S , refl
  push actual q x refl = mark q
  lift actual {S} q y refl = a S , refl , mark q

  keep eligible S x = e S x ≡ true
  nonempty eligible S = a S , valid S
  push eligible q x p = to (image q _) (x , p , refl)
  lift eligible q y p = from (image q y) p

  keep possible S x = ⊤
  nonempty possible S = a S , tt
  push possible q x p = tt
  lift possible q y p with onto q y
  ... | x , t = x , tt , t

  -- B false has only the mark eligible. B true has both bits eligible.
  B : Bool → Stage
  B b = stage Bool two false (λ { false → true ; true → b }) refl

  Tri : Bool → Bool → Stage
  Tri u v = stage Three three center (λ { center → true ; l → u ; r → v }) refl

  off : Report → Bool → Set
  off D b = keep D (B b) true

  actual≠eligible : Same actual eligible → ⊥
  actual≠eligible same with from (same (B true) true) refl
  ... | ()

  eligible≠possible : Same eligible possible → ⊥
  eligible≠possible same with from (same (B false) true) tt
  ... | ()

  actual≠possible : Same actual possible → ⊥
  actual≠possible same with from (same (B false) true) tt
  ... | ()

  private
    binary : ∀ S b (g : X S → Bool) → Onto g → g (a S) ≡ false →
             Fiber (e S) g true ↔ (b ≡ true) → Map S (B b)
    f (binary S b g s m p) = g
    onto (binary S b g s m p) = s
    mark (binary S b g s m p) = m
    image (binary S b g s m p) false = iff (λ _ → refl) (λ _ → a S , valid S , m)
    image (binary S b g s m p) true = p

    pick-l : ∀ b → Map (Tri b b) (B b)
    pick-l b = binary (Tri b b) b isolate-l onto-l refl
      (iff (λ { (l , p , _) → p }) (λ p → l , p , refl))

    pick-r : ∀ b → Map (Tri b b) (B b)
    pick-r b = binary (Tri b b) b isolate-r onto-r refl
      (iff (λ { (r , p , _) → p }) (λ p → r , p , refl))

    merge : Map (Tri false true) (B true)
    f merge center = false
    f merge l = true
    f merge r = true
    onto merge false = center , refl
    onto merge true = r , refl
    mark merge = refl
    image merge false = iff (λ _ → refl) (λ _ → center , refl , refl)
    image merge true = iff (λ _ → refl) (λ _ → r , refl , refl)

    bit : {P : Set} → Dec P → Σ Bool (λ b → P ↔ (b ≡ true))
    bit (yes p) = true , iff (λ _ → refl) (λ _ → p)
    bit (no n) = false , iff (λ p → absurd (n p)) (λ ())

  module Proof (D : Report) where
    seed : ∀ b → keep D (B b) false
    seed b with nonempty D (Tri b b)
    ... | center , w = push D (pick-l b) center w
    ... | l , w = push D (pick-r b) l w
    ... | r , w = push D (pick-l b) r w

    -- Isolating a at bit zero yields a singleton fiber. The other bit
    -- can be eligible or ineligible. The seed works in both cases.
    marked : ∀ S → keep D S (a S)
    marked S with nonempty D S
    ... | y , w with eq (c S) y (a S)
    ...   | yes refl = w
    ...   | no ne = read (bit (search (c S) (e S) t.f))
      where
      module t = Test (c S) (a S) false
      read : Σ Bool (λ b → Fiber (e S) t.f true ↔ (b ≡ true)) → keep D S (a S)
      read (b , p) with lift D (binary S b t.f (t.onto y ne) t.hit p) false (seed b)
      ... | x , r₀ , h = subst (keep D S) (t.unique x h) r₀

    -- Isolating any rival at bit one preserves exactly its eligibility.
    unmarked : ∀ S x → (a S ≡ x → ⊥) → keep D S x ↔ off D (e S x)
    unmarked S x ne = iff forward backward
      where
      module t = Test (c S) x true
      q : Map S (B (e S x))
      q = binary S (e S x) t.f (t.onto (a S) ne) (t.miss (a S) ne)
        (iff (λ { (z , p , h) → subst (λ u → e S u ≡ true) (t.unique z h) p })
             (λ p → x , p , t.hit))
      forward : keep D S x → off D (e S x)
      forward w = subst (keep D (B (e S x))) t.hit (push D q x w)
      backward : off D (e S x) → keep D S x
      backward w with lift D q true w
      ... | z , p , h = subst (keep D S) (t.unique z h) p

    -- One outsider and one insider merge to a single eligible rival.
    monotone : off D false → off D true
    monotone w = push D merge l (from (unmarked (Tri false true) l (λ ())) w)

  compare : ∀ D E → (∀ b → off D b ↔ off E b) → Same D E
  compare D E agree S x with eq (c S) (a S) x
  ... | yes refl = iff (λ _ → Proof.marked E S) (λ _ → Proof.marked D S)
  ... | no ne = iff (λ w → from v (to h (to u w))) (λ w → from u (from h (to v w)))
    where
    u = Proof.unmarked D S x ne
    v = Proof.unmarked E S x ne
    h = agree (e S x)

  data Canonical (D : Report) : Set₁ where
    only-mark : Same D actual → Canonical D
    all-eligible : Same D eligible → Canonical D
    all-points : Same D possible → Canonical D

  exactly-three : ∀ D → Dec (off D false) → Dec (off D true) → Canonical D
  exactly-three D (yes p) _ = all-points (compare D possible λ
    { false → iff (λ _ → tt) (λ _ → p)
    ; true  → iff (λ _ → tt) (λ _ → Proof.monotone D p) })
  exactly-three D (no n) (yes p) = all-eligible (compare D eligible λ
    { false → iff (λ w → absurd (n w)) (λ ())
    ; true  → iff (λ _ → refl) (λ _ → p) })
  exactly-three D (no n) (no m) = only-mark (compare D actual λ
    { false → iff (λ w → absurd (n w)) (λ ())
    ; true  → iff (λ w → absurd (m w)) (λ ()) })
