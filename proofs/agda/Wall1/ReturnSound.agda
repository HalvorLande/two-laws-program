{-# OPTIONS --safe --without-K #-}

module Wall1.ReturnSound where

open import Wall1.ReturnSyntax
open import Wall1.ReturnModel
open import Wall1.ReturnSubstitution
open _×_

module Check (p : Policy) where
  open Eval p
  open Laws p

  -- Input telescope, left to right. The next domain is evaluated at
  -- the arguments already supplied, including all their dependencies.
  data Fits (μ : World) (ρ : Env) : List Expr → List Bool → Set where
    stop : Fits μ ρ [] []
    next : ∀ {A As v vs} → El p (val μ ρ A) →
      Fits μ (push v ρ) As vs → Fits μ ρ (A ∷ As) (v ∷ vs)

  -- A value belongs to a decoded type iff the code is inhabited:
  -- every nonempty decoding is the entire two-element carrier.
  Real : Context → World → Set
  Real Γ μ = ∀ {i As B} → Slot Γ i (decl As B) → ∀ {vs} →
    Fits μ base As vs → El p (val μ (load base vs) B)

  Live : World → Tel → Env → Set
  Live μ nil ρ = ⊤
  Live μ (Δ ▹ A) ρ = Live μ Δ (tail ρ) × El p (val μ (tail ρ) A)

  extend-live : ∀ μ Δ ρ {As vs} → Live μ Δ ρ → Fits μ ρ As vs →
                Live μ (extend Δ As) (load ρ vs)
  extend-live μ Δ ρ h stop = h
  extend-live μ Δ ρ h (next {A} {v = v} a as) =
    extend-live μ (Δ ▹ A) (push v ρ) (h , a) as

  move-live : ∀ μ σ Δ ρ → Live (pull μ σ) Δ ρ → Live μ (image σ Δ) ρ
  move-live μ σ nil ρ h = tt
  move-live μ σ (Δ ▹ A) ρ (h , a) =
    move-live μ σ Δ (tail ρ) h , subst (El p) (sym (slot-law μ σ (tail ρ) A)) a

  variable-law : ∀ μ ρ {Δ i A} → Var Δ i A → Live μ Δ ρ → El p (val μ ρ A)
  variable-law μ ρ (here {A = A}) h rewrite rename-law μ ρ suc A = proj₂ h
  variable-law μ ρ (there {A = A} v) h rewrite rename-law μ ρ suc A =
    variable-law μ (tail ρ) v (proj₁ h)

  pass : ∀ μ ρ D {a b} → val μ ρ a ≤ val μ ρ b →
         El p (val μ ρ (inst D a)) → El p (val μ ρ (inst D b))
  pass μ ρ D {a} {b} h rewrite at μ ρ D a | at μ ρ D b = up p (grow μ ρ D h)

-- In each separation model the corresponding inequality holds for
-- EVERY raw section, even in the presence of arbitrary earlier slots.
lower : ∀ μ ρ A f t → Eval.val fromSeed μ ρ (issued A f t) ≤
                       Eval.val fromSeed μ ρ (inst f t)
lower μ ρ A f t rewrite Laws.at fromSeed μ ρ f point | Laws.at fromSeed μ ρ f t =
  Eval.grow fromSeed μ ρ f low

upper : ∀ μ ρ A f t → Eval.val toSeed μ ρ (inst f t) ≤
                       Eval.val toSeed μ ρ (issued A f t)
upper μ ρ A f t rewrite Laws.at toSeed μ ρ f point | Laws.at toSeed μ ρ f t
  with Eval.val toSeed μ ρ t
... | false = self _
... | true = top _


from-pass : ∀ {p} → From p → ∀ μ ρ A f t D →
  El p (Eval.val p μ ρ (inst D (issued A f t))) →
  El p (Eval.val p μ ρ (inst D (inst f t)))
from-pass outward μ ρ A f t D =
  Check.pass fromSeed μ ρ D {issued A f t} {inst f t} (lower μ ρ A f t)
from-pass both-out μ ρ A f t D h = tt

to-pass : ∀ {p} → To p → ∀ μ ρ A f t D →
  El p (Eval.val p μ ρ (inst D (inst f t))) →
  El p (Eval.val p μ ρ (inst D (issued A f t)))
to-pass inward μ ρ A f t D =
  Check.pass toSeed μ ρ D {inst f t} {issued A f t} (upper μ ρ A f t)
to-pass both-in μ ρ A f t D h = tt

give-pass : ∀ {p} → Enabled p → ∀ v → El p v
give-pass allow v = tt

module Sound (p : Policy) where
  open Eval p
  open Laws p
  open Check p

  mutual
    sound : ∀ {Γ Δ e A} → Der p Γ Δ e A → ∀ μ ρ →
            Real Γ μ → Live μ Δ ρ → El p (val μ ρ A)
    sound (include i d) μ ρ r h = sound d μ ρ (λ s → r (i s)) h
    sound (weaken {A = A} refl d) μ ρ r h rewrite rename-law μ ρ suc A =
      sound d μ (tail ρ) r (proj₁ h)
    sound (level i) μ ρ r h = full p
    sound (raise d) μ ρ r h = full p
    sound unit μ ρ r h = full p
    sound intro μ ρ r h = full p
    sound (var v) μ ρ r h = variable-law μ ρ v h
    sound (call {B = B} {as} s args) μ ρ r h rewrite application μ ρ B as =
      r s (spine args μ ρ r h {base} (λ i → refl))
    sound (use {A} {t = t} f b u) μ ρ r h =
      pass μ ρ A {point} {t} low (sound b μ ρ r h)
    sound (conv d eq) μ ρ r h = subst (El p) (equal μ ρ eq) (sound d μ ρ r h)
    sound (locals {as = as} {A = A} d args) μ ρ r h rewrite application μ ρ A as =
      sound d μ (load base (vals μ ρ as)) r
        (extend-live μ nil base tt (spine args μ ρ r h {base} (λ i → refl)))
    sound (cut {Θ = Θ} {σ} {A = A} d s refl) μ ρ r h rewrite slot-law μ σ ρ A =
      sound d (pull μ σ) ρ (reindex s μ r) (unmove μ σ Θ ρ h)
      where
      unmove : ∀ μ σ Δ ρ → Live μ (image σ Δ) ρ → Live (pull μ σ) Δ ρ
      unmove μ σ nil ρ h = tt
      unmove μ σ (Δ ▹ A) ρ (h , a) = unmove μ σ Δ (tail ρ) h ,
        subst (El p) (slot-law μ σ (tail ρ) A) a
    sound (from {A} {f} {t} D a g u d) μ ρ r h =
      from-pass a μ ρ A f t D (sound d μ ρ r h)
    sound (to {A} {f} {t} D a g u d) μ ρ r h =
      to-pass a μ ρ A f t D (sound d μ ρ r h)
    sound (give {t = t} P a f u d) μ ρ r h = give-pass a (val μ ρ (inst P point))

    spine : ∀ {Γ Δ δ As as} → Args p Γ Δ δ As as → ∀ μ ρ →
            Real Γ μ → Live μ Δ ρ → ∀ {τ} → (∀ i → val μ ρ (δ i) ≡ τ i) →
            Fits μ τ As (vals μ ρ as)
    spine done μ ρ r h k = stop
    spine {δ = δ} (more {a} {A = A} d ds) μ ρ r h k =
      next (subst (El p) (local-law μ ρ δ k A) (sound d μ ρ r h))
           (spine ds μ ρ r h (push-law μ ρ δ k a))

    reindex : ∀ {Γ Ξ σ} → MapTo p Γ Ξ σ → ∀ μ → Real Γ μ → Real Ξ (pull μ σ)
    reindex {σ = σ} (bodies ds) μ r {B = B} s {vs} ok =
      subst (El p) (slot-law μ σ (load base vs) B)
        (sound (ds s) μ (load base vs) r (move-live μ σ _ _
          (extend-live (pull μ σ) nil base tt ok)))
