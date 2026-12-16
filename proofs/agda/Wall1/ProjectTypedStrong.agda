{-# OPTIONS --safe --without-K #-}

module Wall1.ProjectTypedStrong where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.GenericSubstitutionNaturality
import Wall1.ConsumerSyntax as K
import Wall1.ProjectStep as P
open K using (use)
open P using (R)
import Wall1.SpecializeDiamond as S
import Wall1.CompositionSyntax as O

-- A bound on reduction, never an equation for the proposed theory.
-- Forget both side conditions: E and R can always return the method
-- and the second argument, respectively. A literal read then costs
-- two positive steps, even in an annotation or under a binder.
data Fast {V : Set} : KTm V → KTm V → Set where
  beta : ∀ {A b a} → Fast (k-app (k-lam A b) a) (subst (K.one a) b)
  fstβ : ∀ {T a b} → Fast (k-fst (k-pair T a b)) a
  sndβ : ∀ {T a b} → Fast (k-snd (k-pair T a b)) b
  compute : ∀ {p m z} → Fast (use p m z) m
  reset : ∀ {a z} → Fast (R z a) a
  ap₁ : ∀ {f g x} → Fast f g → Fast (k-app f x) (k-app g x)
  ap₂ : ∀ {f x y} → Fast x y → Fast (k-app f x) (k-app f y)
  lam₁ : ∀ {a b t} → Fast a b → Fast (k-lam a t) (k-lam b t)
  lam₂ : ∀ {a t u} → Fast t u → Fast (k-lam a t) (k-lam a u)
  pi₁ : ∀ {a b t} → Fast a b → Fast (k-pi a t) (k-pi b t)
  pi₂ : ∀ {a t u} → Fast t u → Fast (k-pi a t) (k-pi a u)
  sum₁ : ∀ {a b t} → Fast a b → Fast (k-sigma a t) (k-sigma b t)
  sum₂ : ∀ {a t u} → Fast t u → Fast (k-sigma a t) (k-sigma a u)
  pair₀ : ∀ {A B a b} → Fast A B → Fast (k-pair A a b) (k-pair B a b)
  pair₁ : ∀ {A a b t} → Fast a b → Fast (k-pair A a t) (k-pair A b t)
  pair₂ : ∀ {A a b t} → Fast a b → Fast (k-pair A t a) (k-pair A t b)
  pr₁ : ∀ {a b} → Fast a b → Fast (k-fst a) (k-fst b)
  pr₂ : ∀ {a b} → Fast a b → Fast (k-snd a) (k-snd b)

private variable
  V W : Set
  t u v : KTm V

data Strong {V : Set} (t : KTm V) : Set where
  acc : (∀ {u} → Fast t u → Strong u) → Strong t

below : Strong t → Fast t u → Strong u
below (acc f) p = f p

data Trace {V : Set} (t : KTm V) : KTm V → Set where
  one : Fast t u → Trace t u
  two : Fast t u → Fast u v → Trace t v

lift : {f : KTm V → KTm W} →
       (∀ {t u} → Fast t u → Fast (f t) (f u)) →
       ∀ {t u} → Trace t u → Trace (f t) (f u)
lift h (one p) = one (h p)
lift h (two p q) = two (h p) (h q)

simulate : P.Step t u → Trace t u
simulate P.beta = one beta
simulate P.fstβ = one fstβ
simulate P.sndβ = one sndβ
simulate P.compute = one compute
simulate P.reset = one reset
simulate P.read = two reset compute
simulate (P.ap₁ p) = lift ap₁ (simulate p)
simulate (P.ap₂ p) = lift ap₂ (simulate p)
simulate (P.lam₁ p) = lift lam₁ (simulate p)
simulate (P.lam₂ p) = lift lam₂ (simulate p)
simulate (P.pi₁ p) = lift pi₁ (simulate p)
simulate (P.pi₂ p) = lift pi₂ (simulate p)
simulate (P.sum₁ p) = lift sum₁ (simulate p)
simulate (P.sum₂ p) = lift sum₂ (simulate p)
simulate (P.pair₀ p) = lift pair₀ (simulate p)
simulate (P.pair₁ p) = lift pair₁ (simulate p)
simulate (P.pair₂ p) = lift pair₂ (simulate p)
simulate (P.pr₁ p) = lift pr₁ (simulate p)
simulate (P.pr₂ p) = lift pr₂ (simulate p)

transfer : Strong t → P.SN t
transfer {t = t} (acc f) = P.acc (λ p → go (simulate p))
  where
  go : ∀ {u} → Trace t u → P.SN u
  go (one p) = transfer (f p)
  go (two p q) with f p
  ... | acc g = transfer (g q)

private
  exchange : (σ : Sub V W) (a : KTm V) (b : KTm (Lift V)) →
             subst σ (subst (K.one a) b) ≡
             subst (K.one (subst σ a)) (subst (lift-sub σ) b)
  exchange σ a b = trans (cong (subst σ) (sym (S.bridge b a)))
    (trans (O.cut-subst σ a b) (S.bridge (subst (lift-sub σ) b) (subst σ a)))

move : (σ : Sub V W) {t u : KTm V} → Fast t u → Fast (subst σ t) (subst σ u)
move σ (beta {b = b} {a}) rewrite exchange σ a b = beta
move σ fstβ = fstβ
move σ sndβ = sndβ
move σ compute = compute
move σ reset = reset
move σ (ap₁ p) = ap₁ (move σ p)
move σ (ap₂ p) = ap₂ (move σ p)
move σ (lam₁ p) = lam₁ (move σ p)
move σ (lam₂ p) = lam₂ (move (lift-sub σ) p)
move σ (pi₁ p) = pi₁ (move σ p)
move σ (pi₂ p) = pi₂ (move (lift-sub σ) p)
move σ (sum₁ p) = sum₁ (move σ p)
move σ (sum₂ p) = sum₂ (move (lift-sub σ) p)
move σ (pair₀ p) = pair₀ (move σ p)
move σ (pair₁ p) = pair₁ (move σ p)
move σ (pair₂ p) = pair₂ (move σ p)
move σ (pr₁ p) = pr₁ (move σ p)
move σ (pr₂ p) = pr₂ (move σ p)

-- Instantiating a body with a fresh inert constant reflects termination.
-- In fact the constant can be replaced by an arbitrary substitution.
pull : (σ : Sub V W) (t : KTm V) → Strong (subst σ t) → Strong t
pull σ t (acc f) = acc (λ {u} p → pull σ u (f (move σ p)))
