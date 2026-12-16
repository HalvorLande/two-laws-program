{-# OPTIONS --safe --without-K #-}

module Wall1.RepresentUnit where

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.GenericSubstitutionNaturality
import Wall1.ConsumerSyntax as K
open import Wall1.ProjectStep
import Wall1.ProjectOld as O
open O using (Old)
import Wall1.ProjectGraph as Q
import Wall1.TransportJoin as J
open J using (_≈_)
import Wall1.TransportCongruence as G
open import Wall1.ReflectBackend using (_×_)

private variable
  V W Z : Set
  a b c d f g i j r s t u v w x y z A B : KTm V
open import Wall1.FunIndexBackend using (C)
import Wall1.TransportParallel as U
open U using (_▷_)
open K using (use; section)

-- Simultaneously contract exactly the E redexes already present.
-- A newly exposed redex can wait. This operation must be deterministic
-- at the repeated slots of a read, including the two motive bodies.
private
  payload : KTm V → KTm V
  payload (k-app _ a) = a
  payload t = t

  finish : KTm V → KTm V → KTm V → KTm V → KTm V
  finish (k-app (k-app (k-global 0) _) _) k-unit g y = payload g
  finish _ _ g y = k-app g y

  data View {V : Set} : KTm V → KTm V → Set₁ where
    hit : ∀ {p m} → View (section p m) k-unit
    cold : ∀ {f x} → (∀ {g y} → finish f x g y ≡ k-app g y) →
           (∀ {W : Set} (ρ : V → W) {g y} → finish (rename ρ f) (rename ρ x) g y ≡ k-app g y) →
           View f x

  view : (f x : KTm V) → View f x
  view (k-var _) x = cold refl (λ _ → refl)
  view (k-sort _) x = cold refl (λ _ → refl)
  view k-unit x = cold refl (λ _ → refl)
  view k-unit-ty x = cold refl (λ _ → refl)
  view (k-global _) x = cold refl (λ _ → refl)
  view (k-pi _ _) x = cold refl (λ _ → refl)
  view (k-sigma _ _) x = cold refl (λ _ → refl)
  view (k-lam _ _) x = cold refl (λ _ → refl)
  view (k-pair _ _ _) x = cold refl (λ _ → refl)
  view (k-fst _) x = cold refl (λ _ → refl)
  view (k-snd _) x = cold refl (λ _ → refl)
  view (k-app (k-var _) _) x = cold refl (λ _ → refl)
  view (k-app (k-sort _) _) x = cold refl (λ _ → refl)
  view (k-app k-unit _) x = cold refl (λ _ → refl)
  view (k-app k-unit-ty _) x = cold refl (λ _ → refl)
  view (k-app (k-global _) _) x = cold refl (λ _ → refl)
  view (k-app (k-pi _ _) _) x = cold refl (λ _ → refl)
  view (k-app (k-sigma _ _) _) x = cold refl (λ _ → refl)
  view (k-app (k-lam _ _) _) x = cold refl (λ _ → refl)
  view (k-app (k-pair _ _ _) _) x = cold refl (λ _ → refl)
  view (k-app (k-fst _) _) x = cold refl (λ _ → refl)
  view (k-app (k-snd _) _) x = cold refl (λ _ → refl)
  view (k-app (k-app (k-var _) _) _) x = cold refl (λ _ → refl)
  view (k-app (k-app (k-sort _) _) _) x = cold refl (λ _ → refl)
  view (k-app (k-app k-unit _) _) x = cold refl (λ _ → refl)
  view (k-app (k-app k-unit-ty _) _) x = cold refl (λ _ → refl)
  view (k-app (k-app (k-global (suc _)) _) _) x = cold refl (λ _ → refl)
  view (k-app (k-app (k-pi _ _) _) _) x = cold refl (λ _ → refl)
  view (k-app (k-app (k-sigma _ _) _) _) x = cold refl (λ _ → refl)
  view (k-app (k-app (k-lam _ _) _) _) x = cold refl (λ _ → refl)
  view (k-app (k-app (k-app _ _) _) _) x = cold refl (λ _ → refl)
  view (k-app (k-app (k-pair _ _ _) _) _) x = cold refl (λ _ → refl)
  view (k-app (k-app (k-fst _) _) _) x = cold refl (λ _ → refl)
  view (k-app (k-app (k-snd _) _) _) x = cold refl (λ _ → refl)
  view (k-app (k-app (k-global 0) _) _) (k-var _) = cold refl (λ _ → refl)
  view (k-app (k-app (k-global 0) _) _) (k-sort _) = cold refl (λ _ → refl)
  view (k-app (k-app (k-global 0) _) _) k-unit-ty = cold refl (λ _ → refl)
  view (k-app (k-app (k-global 0) _) _) (k-global _) = cold refl (λ _ → refl)
  view (k-app (k-app (k-global 0) _) _) (k-pi _ _) = cold refl (λ _ → refl)
  view (k-app (k-app (k-global 0) _) _) (k-sigma _ _) = cold refl (λ _ → refl)
  view (k-app (k-app (k-global 0) _) _) (k-lam _ _) = cold refl (λ _ → refl)
  view (k-app (k-app (k-global 0) _) _) (k-app _ _) = cold refl (λ _ → refl)
  view (k-app (k-app (k-global 0) _) _) (k-pair _ _ _) = cold refl (λ _ → refl)
  view (k-app (k-app (k-global 0) _) _) (k-fst _) = cold refl (λ _ → refl)
  view (k-app (k-app (k-global 0) _) _) (k-snd _) = cold refl (λ _ → refl)
  view (k-app (k-app (k-global 0) _) _) k-unit = hit

dev : KTm V → KTm V
dev (k-sort n) = k-sort n
dev (k-var x) = k-var x
dev (k-global n) = k-global n
dev k-unit = k-unit
dev k-unit-ty = k-unit-ty
dev (k-app f x) = finish f x (dev f) (dev x)
dev (k-pi a b) = k-pi (dev a) (dev b)
dev (k-sigma a b) = k-sigma (dev a) (dev b)
dev (k-lam a b) = k-lam (dev a) (dev b)
dev (k-pair A a b) = k-pair (dev A) (dev a) (dev b)
dev (k-fst t) = k-fst (dev t)
dev (k-snd t) = k-snd (dev t)

private
  ren : (ρ : V → W) (a : KTm V) → dev (rename ρ a) ≡ rename ρ (dev a)
  ren ρ (k-sort _) = refl
  ren ρ (k-var _) = refl
  ren ρ (k-global _) = refl
  ren ρ k-unit = refl
  ren ρ k-unit-ty = refl
  ren ρ (k-pi a b) = cong₂ k-pi (ren ρ a) (ren (lift-ren ρ) b)
  ren ρ (k-sigma a b) = cong₂ k-sigma (ren ρ a) (ren (lift-ren ρ) b)
  ren ρ (k-lam a b) = cong₂ k-lam (ren ρ a) (ren (lift-ren ρ) b)
  ren ρ (k-pair A a b) = cong₃ k-pair (ren ρ A) (ren ρ a) (ren ρ b)
  ren ρ (k-fst a) = cong k-fst (ren ρ a)
  ren ρ (k-snd a) = cong k-snd (ren ρ a)
  ren ρ (k-app f x) with view f x
  ... | hit {m = m} = ren ρ m
  ... | cold p q = trans (q ρ) (trans (cong₂ k-app (ren ρ f) (ren ρ x))
    (cong (rename ρ) (sym p)))

  apply : ∀ {f g x y : KTm V} → f ▷ g → x ▷ y → g ▷ dev f → y ▷ dev x →
          k-app g y ▷ dev (k-app f x)
  apply {f = f} {x = x} p q l r with view f x
  ... | cold e _ rewrite e {dev f} {dev x} = U.app l r
  apply (U.app (U.app U.glob _) _) U.star (U.app _ h) _ | hit = U.fire h

triangle : a ▷ b → b ▷ dev a
triangle U.sort = U.sort
triangle U.var = U.var
triangle U.star = U.star
triangle U.glob = U.glob
triangle U.unitTy = U.unitTy
triangle (U.app p q) = apply p q (triangle p) (triangle q)
triangle (U.lam p q) = U.lam (triangle p) (triangle q)
triangle (U.pi p q) = U.pi (triangle p) (triangle q)
triangle (U.sig p q) = U.sig (triangle p) (triangle q)
triangle (U.pair p q h) = U.pair (triangle p) (triangle q) (triangle h)
triangle (U.first p) = U.first (triangle p)
triangle (U.second p) = U.second (triangle p)
triangle (U.fire p) = triangle p

develops : (a : KTm V) → K.Steps K.plus-compute a (dev a)
develops a = J.exec (triangle (U.stay a))

private
  finish-app : (f x : KTm V) → Steps (k-app (dev f) (dev x)) (dev (k-app f x))
  finish-app f x with view f x
  ... | hit = once compute
  ... | cold e _ rewrite e {dev f} {dev x} = done

  beta-sub : ∀ (x : KTm V) (t : KTm (Lift V)) →
             Steps (subst (K.one (dev x)) (dev t)) (dev (subst (K.one x) t))
  beta-sub x t = O.embed (J.exec (triangle
    (U.plug {σ = K.one x} {τ = K.one (dev x)}
      (λ { bound → triangle (U.stay x) ; (free i) → U.var }) (triangle (U.stay t)))))

  -- Computing the inner E first destroys a literal read only at
  -- the point, where reset, beta and the outer E give its answer.
  readout : ∀ (A r x y : KTm V) →
            Steps (dev (R r (C A r x y))) (dev x)
  readout A r x y with view (section (Wall1.FunIndexBackend.F A) (k-lam A k-unit)) r
  ... | hit = more reset (more (ap₂ beta) (once compute))
  ... | cold e _ rewrite e {dev (section (Wall1.FunIndexBackend.F A) (k-lam A k-unit))} {dev r}
                         | ren free A = once read

-- Monotonicity for all steps. A newly exposed Unit computation
-- is performed on the target. A previously exposed one can only
-- propagate a step from the method.
forward-step : Step a b → Steps (dev a) (dev b)
forward-step (beta {b = b} {a}) = more beta (beta-sub a b)
forward-step fstβ = once fstβ
forward-step sndβ = once sndβ
forward-step compute = done
forward-step reset = once reset
forward-step (read {A} {r} {x} {y}) = readout A r x y
forward-step (ap₁ {f} {g} {x} p) with view f x
... | cold e _ rewrite e {dev f} {dev x} =
  append (inside ap₁ (forward-step p)) (finish-app g x)
forward-step (ap₁ (ap₁ (ap₁ ()))) | hit
forward-step (ap₁ (ap₁ (ap₂ _))) | hit = done
forward-step (ap₁ (ap₂ p)) | hit = forward-step p
forward-step (ap₂ {f} {x} {y} p) with view f x
... | cold e _ rewrite e {dev f} {dev x} =
  append (inside ap₂ (forward-step p)) (finish-app f y)
forward-step (ap₂ ()) | hit
forward-step (pi₁ p) = inside pi₁ (forward-step p)
forward-step (pi₂ p) = inside pi₂ (forward-step p)
forward-step (sum₁ p) = inside sum₁ (forward-step p)
forward-step (sum₂ p) = inside sum₂ (forward-step p)
forward-step (lam₁ p) = inside lam₁ (forward-step p)
forward-step (lam₂ p) = inside lam₂ (forward-step p)
forward-step (pair₀ p) = inside pair₀ (forward-step p)
forward-step (pair₁ p) = inside pair₁ (forward-step p)
forward-step (pair₂ p) = inside pair₂ (forward-step p)
forward-step (pr₁ p) = inside pr₁ (forward-step p)
forward-step (pr₂ p) = inside pr₂ (forward-step p)
