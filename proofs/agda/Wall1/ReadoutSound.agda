{-# OPTIONS --safe --without-K #-}

module Wall1.ReadoutSound where

open import Wall1.ReturnSyntax
open import Wall1.ReadoutTrace
open import Wall1.ReadoutSubstitution
open _×_

-- Separate the common derivation induction from the decoding of
-- small types. This also lets us interpret a fresh predicate and
-- evidence telescope without treating either as a data operation.
record Reading : Set₁ where
  field
    accepts : Class → Tree → Set
    level-ok : accepts universe high
    unit-ok : accepts universe low
    point-ok : accepts index star
    index-kind : ∀ {t} → accepts index t → kind t ≡ object
    step-ok : ∀ {A b t} → accepts universe A → accepts (kind A) b →
              accepts index t → accepts (kind A) (branch A b t)

module Interpret (R : Reading) where
  open Reading R
  -- Realizability of an open signature. Slot images can inspect the
  -- complete list of traces. No restrictions on intermediate arities.
  data Fits (μ : World) (ρ : Env) : List Expr → List Tree → Set where
    stop : Fits μ ρ [] []
    next : ∀ {A As v vs} → accepts (kind (val μ ρ A)) v →
      Fits μ (push v ρ) As vs → Fits μ ρ (A ∷ As) (v ∷ vs)

  Real : Context → World → Set
  Real Γ μ = ∀ {i As B} → Slot Γ i (decl As B) → ∀ {vs} →
    Fits μ base As vs → accepts (kind (val μ (load base vs) B)) (run (μ i) vs)

  Live : World → Tel → Env → Set
  Live μ nil ρ = ⊤
  Live μ (Δ ▹ A) ρ = Live μ Δ (tail ρ) × accepts (kind (val μ (tail ρ) A)) (ρ 0)

  extend-live : ∀ μ Δ ρ {As vs} → Live μ Δ ρ → Fits μ ρ As vs →
                Live μ (extend Δ As) (load ρ vs)
  extend-live μ Δ ρ h stop = h
  extend-live μ Δ ρ h (next {A} {v = v} a as) =
    extend-live μ (Δ ▹ A) (push v ρ) (h , a) as

  move-live : ∀ μ σ Δ ρ → Live (pull μ σ) Δ ρ → Live μ (image σ Δ) ρ
  move-live μ σ nil ρ h = tt
  move-live μ σ (Δ ▹ A) ρ (h , a) rewrite slot-law μ σ (tail ρ) A =
    move-live μ σ Δ (tail ρ) h , a

  unmove : ∀ μ σ Δ ρ → Live μ (image σ Δ) ρ → Live (pull μ σ) Δ ρ
  unmove μ σ nil ρ h = tt
  unmove μ σ (Δ ▹ A) ρ (h , a) = unmove μ σ Δ (tail ρ) h ,
    subst (λ e → accepts (kind e) (ρ 0)) (slot-law μ σ (tail ρ) A) a

  variable-law : ∀ μ ρ {Δ i A} → Var Δ i A → Live μ Δ ρ → accepts (kind (val μ ρ A)) (ρ i)
  variable-law μ ρ (here {A = A}) h rewrite rename-law μ ρ suc A = proj₂ h
  variable-law μ ρ (there {A = A} v) h rewrite rename-law μ ρ suc A =
    variable-law μ (tail ρ) v (proj₁ h)

  -- A Unit index can vary along a section without changing the class
  -- of the result. This covers even the optional retyping rules.
  along : ∀ μ ρ A t → accepts index (val μ ρ t) →
    kind (val μ ρ (inst A point)) ≡ kind (val μ ρ (inst A t))
  along μ ρ A t d = through-class μ ρ A {point} {t} (sym (index-kind d))

  use-law : ∀ μ ρ A b t → accepts universe (val μ (push star ρ) A) →
            accepts (kind (val μ ρ (inst A point))) (val μ ρ b) →
            accepts index (val μ ρ t) →
            accepts (kind (val μ ρ (inst A t))) (val μ ρ (elim A b t))
  use-law μ ρ A b t a m u = subst (λ k → accepts k (val μ ρ (elim A b t)))
    (trans (cong kind (sym (at μ ρ A point))) (along μ ρ A t u))
    (step-ok a (subst (λ v → accepts (kind v) (val μ ρ b)) (at μ ρ A point) m) u)

  module Check (p : Policy) where
    mutual
      sound : ∀ {Γ Δ e A} → Der p Γ Δ e A → ∀ μ ρ →
        Real Γ μ → Live μ Δ ρ → accepts (kind (val μ ρ A)) (val μ ρ e)
      sound (include i d) μ ρ r h = sound d μ ρ (λ s → r (i s)) h
      sound (weaken {e = e} {A} refl d) μ ρ r h
        rewrite rename-law μ ρ suc e | rename-law μ ρ suc A = sound d μ (tail ρ) r (proj₁ h)
      sound (level i) μ ρ r h = level-ok
      sound (raise d) μ ρ r h = sound d μ ρ r h
      sound unit μ ρ r h = unit-ok
      sound intro μ ρ r h = point-ok
      sound (var v) μ ρ r h = variable-law μ ρ v h
      sound (call {B = B} {as} s args) μ ρ r h rewrite application μ ρ B as =
        r s (spine args μ ρ r h {base} (λ i → refl))
      sound (use {A} {b} {t} a m u) μ ρ r h = use-law μ ρ A b t
        (sound a μ (push star ρ) r (h , point-ok)) (sound m μ ρ r h) (sound u μ ρ r h)
      sound (conv {e = e} d eq) μ ρ r h =
        subst (λ k → accepts k (val μ ρ e)) (equal μ ρ eq) (sound d μ ρ r h)
      sound (locals {as = as} {e} {A} d args) μ ρ r h
        rewrite application μ ρ A as | application μ ρ e as =
        sound d μ (load base (vals μ ρ as)) r
          (extend-live μ nil base tt (spine args μ ρ r h {base} (λ i → refl)))
      sound (cut {Θ = Θ} {σ} {e} {A} d s refl) μ ρ r h
        rewrite slot-law μ σ ρ A | slot-law μ σ ρ e =
        sound d (pull μ σ) ρ (reindex s μ r) (unmove μ σ Θ ρ h)
      sound (from {A} {f} {t} {q} D _ _ u d) μ ρ r h =
        subst (λ k → accepts k (val μ ρ q))
          (through-class μ ρ D {issued A f t} {inst f t} (along μ ρ f t (sound u μ ρ r h)))
          (sound d μ ρ r h)
      sound (to {A} {f} {t} {q} D _ _ u d) μ ρ r h =
        subst (λ k → accepts k (val μ ρ q))
          (through-class μ ρ D {inst f t} {issued A f t} (sym (along μ ρ f t (sound u μ ρ r h))))
          (sound d μ ρ r h)
      sound (give {m} {t} P _ _ u d) μ ρ r h =
        subst (λ k → accepts k (val μ ρ m)) (sym (along μ ρ P t (sound u μ ρ r h)))
          (sound d μ ρ r h)

      spine : ∀ {Γ Δ δ As as} → Args p Γ Δ δ As as → ∀ μ ρ → Real Γ μ → Live μ Δ ρ →
              ∀ {τ} → (∀ i → val μ ρ (δ i) ≡ τ i) → Fits μ τ As (vals μ ρ as)
      spine done μ ρ r h k = stop
      spine {δ = δ} (more {a} {A = A} d ds) μ ρ r h k =
        next (subst (λ q → accepts (kind q) (val μ ρ a)) (local-law μ ρ δ k A)
          (sound d μ ρ r h)) (spine ds μ ρ r h (push-law μ ρ δ k a))

      reindex : ∀ {Γ Ξ σ} → MapTo p Γ Ξ σ → ∀ μ → Real Γ μ → Real Ξ (pull μ σ)
      reindex {σ = σ} (bodies ds) μ r {i} {B = B} s {vs} ok =
        subst (λ a → accepts (kind a) (val μ (load base vs) (σ i))) (slot-law μ σ (load base vs) B)
          (sound (ds s) μ (load base vs) r (move-live μ σ _ _
            (extend-live (pull μ σ) nil base tt ok)))

ordinary : Reading
ordinary = record
  { accepts = Good
  ; level-ok = code level
  ; unit-ok = code unit
  ; point-ok = seed
  ; index-kind = at-index
  ; step-ok = λ a b t → use-at (pure a) b t
  }

open Interpret ordinary public
