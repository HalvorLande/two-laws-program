{-# OPTIONS --safe --without-K #-}

module Wall1.BehaveDependent where

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.GenericSubstitutionNaturality
import Wall1.ConsumerSyntax as K
open import Wall1.ProjectStep
import Wall1.ProjectOld as O
open O using (Old)
import Wall1.ProjectPaths as P
import Wall1.RepresentStrip as L
import Wall1.ProjectSub as U
open import Wall1.CompositionSyntax using (here; up; cut; one; under; drop)
import Wall1.TransportJoin as J
open J using (_≈_)
import Wall1.TransportCongruence as G
open import Wall1.ReflectBackend using (_×_)
open import Wall1.BehavePoint using (Stable; Must; delay; constant)

private variable
  V W Z : Set
  a b c d f g i j r s t u v w x y z A B : KTm V

open import Wall1.BehaveRelation
open import Wall1.BehaveEnv
import Wall1.BehavePoint as D
import Wall1.BehaveFrame as H

-- The body family is only constrained at admitted environments.
-- Quantifying over certificates avoids any assumption at invalid ones.
guard : {A : Set} → (A → Rel W) → Rel W
eq (guard F) t u = ∀ h → eq (F h) t u
flip (guard F) e h = flip (F h) (e h)
chain (guard F) e d h = chain (F h) (e h) (d h)
reduct (guard F) p e h = reduct (F h) p (e h)
old (guard F) p e h = old (F h) p (e h)
wait (guard F) p e h = wait (F h) p (e h)

module Rules {V W : Set} (Γ : World V W) (X : Ty Γ) (Y : Ty (Γ ▻ X)) where
  fiber : Sub V W → KTm W → Rel W
  fiber σ x = at Y (push σ x)

  resp : {σ : Sub V W} → rel Γ σ σ → Family (at X σ) (fiber σ)
  resp {σ} h {x} {y} = λ p → coe Y {push σ x} {push σ y} (h , p)

  Pi : Ty Γ
  at Pi σ = guard (λ h → Dep.Fn (at X σ) (fiber σ) (resp {σ} h))
  coe Pi {σ} {τ} h e _ {x} {y} p =
    coe Y {push σ x} {push τ x} (h , self (at X σ) q) (e (left Γ h) q)
    where
    q = coe X (rev Γ h) p

  Sum : Ty Γ
  at Sum σ = guard (λ h → Dep.Pair (at X σ) (fiber σ) (resp {σ} h))
  coe Sum {σ} {τ} h {t} e _ =
    coe X h p , coe Y {push σ (k-fst t)} {push τ (k-fst t)} (h , self (at X σ) p) q
    where
    p = fst (e (left Γ h))
    q = snd (e (left Γ h))

  inst : {x : KTm V} → Judgment X x x → Ty Γ
  inst {x} p = pull {Δ = Γ} Y (one x) (single X {x} p)

  domain : {x y : KTm V} → Judgment X x y → Judgment X x x
  domain p {σ} {τ} h = chain (at X σ) (p h)
    (flip (at X σ) (coe X (rev Γ h) (p (left Γ (rev Γ h)))))

  apply : {f g x y : KTm V} → Judgment Pi f g → (p : Judgment X x y) →
          Judgment (inst {x} (domain {x} {y} p)) (k-app f x) (k-app g y)
  apply {x = x} q p {σ} h =
    coe Y {push σ (subst σ x)} {σ ∘s one x} (left Γ h , self (at X σ) (p h))
      (q h (left Γ h) (p h))

  -- The body is evaluated at the extended assignment after beta.
  beta-env : (σ : Sub V W) (x A : KTm W) (b : KTm (Lift V)) →
    k-app (k-lam A (subst (lift-sub σ) b)) x ≈ subst (push σ x) b
  beta-env σ x A b = J.via (J.forward (K.more K.beta K.done))
    (G.by-eq (trans (subst-comp (K.one x) (lift-sub σ) b)
      (subst-cong (λ { bound → refl ; (free i) → K.unpack (σ i) x }) b)))

  abstract-body : {b c : KTm (Lift V)} (A B : KTm V) → Judgment Y b c →
                  Judgment Pi (k-lam A b) (k-lam B c)
  abstract-body {b} {c} A B p {σ} {τ} h _ {x} {y} r =
    both (fiber σ x) (beta-env σ x (subst σ A) b) (beta-env τ y (subst τ B) c)
      (p {push σ x} {push τ y} (h , r))

  first : {t u : KTm V} → Judgment Sum t u → Judgment X (k-fst t) (k-fst u)
  first p h = fst (p h (left Γ h))

  second : {t u : KTm V} (p : Judgment Sum t u) →
           Judgment (inst {k-fst t} (domain {k-fst t} {k-fst u} (first {t} {u} p)))
                    (k-snd t) (k-snd u)
  second {t} p {σ} h =
    coe Y {push σ (k-fst (subst σ t))} {σ ∘s one (k-fst t)}
      (left Γ h , self (at X σ) (fst (p h (left Γ h)))) (snd (p h (left Γ h)))

  pair : {x y t u : KTm V} (A B : KTm V) (p : Judgment X x y) →
         Judgment (inst {x} (domain {x} {y} p)) t u →
         Judgment Sum (k-pair A x t) (k-pair B y u)
  pair {x} {y} {t} A B p q {σ} h _ =
    both (at X σ) (J.forward (K.more K.fstβ K.done)) (J.forward (K.more K.fstβ K.done)) (p h) ,
    coe Y {σ ∘s one x} {push σ (k-fst (subst σ (k-pair A x t)))}
      (left Γ h , flip (at X σ) (old (at X σ) (J.forward (K.more K.fstβ K.done))
                                           (self (at X σ) (p h))))
      (both (at Y (σ ∘s one x)) (J.forward (K.more K.sndβ K.done))
                                (J.forward (K.more K.sndβ K.done)) (q h))
