{-# OPTIONS --safe --without-K #-}

module Wall1.ReadoutIndependence where

open import Wall1.ReturnSyntax
open import Wall1.ReadoutTrace

open import Wall1.ReadoutLiteral
open import Wall1.TransportAnchor using (pi; lam; app; sigma; pair; fst; snd)

-- Only the Unit variables introduced by motive binders must agree.
-- In particular even the slots v,w can be changed simultaneously.
-- No side condition on the *new* values or their types is necessary.
Respect : Env → Images → Images → Set
Respect ρ σ τ = ∀ i → Clear (ρ i) → σ i ≡ τ i

above : ∀ {ρ σ τ} → Respect ρ σ τ → Respect (push star ρ) (under σ) (under τ)
above h zero _ = refl
above h (suc i) p = cong (rename suc) (h i p)

private
  impossible : ∀ {A : Set} → Clear bad → A
  impossible ()

free : ∀ {ρ σ τ} (e : Expr) → Clear (val world ρ e) → Respect ρ σ τ → plug σ e ≡ plug τ e
free (local i) c h = h i c
free (meta 0 (a ∷ [])) (pred c) h rewrite free a c h = refl
free (meta 0 []) c h = impossible c
free (meta 0 (_ ∷ _ ∷ _)) c h = impossible c
free (meta 1 []) () h
free (meta 1 (_ ∷ _)) c h = impossible c
free (meta 2 []) () h
free (meta 2 (_ ∷ _)) c h = impossible c
free (meta (suc (suc (suc _))) _) c h = impossible c
free {ρ} {σ} {τ} (elim A b t) (node a m u) h
  rewrite free {push star ρ} {under σ} {under τ} A a (above h)
        | free {ρ} {σ} {τ} b m h | free {ρ} {σ} {τ} t u h = refl
free (sort _) _ h = refl
free (unit-type) _ h = refl
free (point) _ h = refl
free (pi _ _) _ h = refl
free (lam _ _) _ h = refl
free (app _ _) _ h = refl
free (sigma _ _) _ h = refl
free (pair _ _ _) _ h = refl
free (fst _) _ h = refl
free (snd _) _ h = refl

fixed : ∀ {ρ σ τ} (e : Expr) → Clear (val world ρ e) → σ 0 ≡ τ 0 → act σ e ≡ act τ e
fixed (local i) _ h = refl
fixed {ρ} {σ} {τ} (meta 0 (a ∷ [])) (pred c) h rewrite fixed {ρ} {σ} {τ} a c h | h = refl
fixed (meta 0 []) c h = impossible c
fixed (meta 0 (_ ∷ _ ∷ _)) c h = impossible c
fixed (meta 1 []) () h
fixed (meta 1 (_ ∷ _)) c h = impossible c
fixed (meta 2 []) () h
fixed (meta 2 (_ ∷ _)) c h = impossible c
fixed (meta (suc (suc (suc _))) _) c h = impossible c
fixed {ρ} {σ} {τ} (elim A b t) (node a m u) h
  rewrite fixed {push star ρ} {σ} {τ} A a h
        | fixed {ρ} {σ} {τ} b m h | fixed {ρ} {σ} {τ} t u h = refl
fixed (sort _) _ h = refl
fixed (unit-type) _ h = refl
fixed (point) _ h = refl
fixed (pi _ _) _ h = refl
fixed (lam _ _) _ h = refl
fixed (app _ _) _ h = refl
fixed (sigma _ _) _ h = refl
fixed (pair _ _ _) _ h = refl
fixed (fst _) _ h = refl
fixed (snd _) _ h = refl

private
  absent : ∀ n i k → Clear (mark n i k) → ⊥
  absent zero i k ()
  absent (suc n) zero k ()
  absent (suc n) (suc i) k h = absent n i k h

ignore : ∀ n {σ τ} → Respect (names n) σ τ
ignore n i p = ⊥-elim (absent n i i p)

independent : ∀ {p n e} → Der p Γ (inputs n) e unit-type →
              ∀ σ τ → plug σ e ≡ plug τ e
independent {n = n} {e} d σ τ = free {names n} {σ} {τ} e (clean (checked d)) (ignore n)

independent-slots : ∀ {p n e} → Der p Γ (inputs n) e unit-type →
                    ∀ σ τ → σ 0 ≡ τ 0 → act σ e ≡ act τ e
independent-slots {n = n} {e} d σ τ = fixed {names n} {σ} {τ} e (clean (checked d))

-- A family declared by an actual expression of the prefix forgets
-- every argument supplied for its most recent payload parameter.
same-type : ∀ {p n e i} → Der p Γ (inputs (suc n)) e (sort i) →
            ∀ l r → inst e l ≡ inst e r
same-type {n = n} {e} d l r = free {names (suc n)} {push l local} {push r local}
  e (pure (checked d)) (ignore (suc n))

-- An explicit conditional transport can always be reproduced at
-- this predicate without mentioning the comparison, even if l and r
-- have no authenticated link. This is equality of *type syntax*.
reuse : ∀ {p n F i q l r} → Der p Γ (inputs (suc n)) F (sort i) →
        Der p Γ (inputs n) q (inst F l) → Der p Γ (inputs n) q (inst F r)
reuse {p} {n} {q = q} {l} {r} f = subst (Der p Γ (inputs n) q) (same-type f l r)

-- Actual use of an authenticated constructor at an arbitrary predicate
-- is already included in Der. No equality between arbitrary endpoints
-- is installed by the previous observation.
send : ∀ {p Ξ Δ a b q} F → Der p Ξ Δ q (inst F (elim a b point)) →
       Der p Ξ Δ q (inst F b)
send F d = conv d (through F compute)
