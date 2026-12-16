{-# OPTIONS --safe --without-K #-}

module Wall1.BehaveSection where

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
open import Wall1.BehaveDependent using (module Rules)
import Wall1.BehavePoint as D
import Wall1.BehaveFrame as H

-- Dependent Unit elimination, extensionality and the delayed section
-- in arbitrary related assignments. The family may itself be functional.
module Over {V W : Set} (Γ : World V W) (Y : Ty (Γ ▻ plain Γ Unit)) where
  open Rules Γ (plain Γ Unit) Y

  base : Ty Γ
  base = inst {k-unit} (λ _ → D.point , D.point)

  at-point : {f g : KTm V} → Judgment Pi f g →
             Judgment base (k-app f k-unit) (k-app g k-unit)
  at-point {f} {g} h = apply {f} {g} {k-unit} {k-unit} h (λ _ → D.point , D.point)

  compare-point : {f g : KTm V} → Judgment Pi f f → Judgment Pi g g →
    Judgment base (k-app f k-unit) (k-app g k-unit) → Judgment Pi f g
  compare-point p q e {σ} {τ} h l {x} {y} (a , b) =
    chain (fiber σ x) (p l l (a , D.point))
      (coe Y {σ ∘s one k-unit} {push σ x} (l , D.point , a)
        (chain (at base σ) (e h)
          (coe Y {push τ k-unit} {σ ∘s one k-unit} (rev Γ h , D.point , D.point)
            (q (left Γ (rev Γ h)) (left Γ (rev Γ h)) (D.point , b)))))

  reduce-reader : {r s t u : KTm V} →
    (p : Judgment (plain Γ Unit) r s) → Judgment base t u →
    Judgment (inst {r} (domain {r} {s} p)) (R r t) u
  reduce-reader {r} p q {σ} h =
    coe Y {σ ∘s one k-unit} {σ ∘s one r} (left Γ h , D.point , fst (p h))
      (expand (at base σ) (fst (p h)) (q h))

  eliminate : {r s t u : KTm V} (A B : KTm V) →
    (p : Judgment (plain Γ Unit) r s) → Judgment base t u →
    Judgment (inst {r} (domain {r} {s} p)) (K.use A t r) (K.use B u s)
  eliminate {r} A B p q {σ} h =
    coe Y {σ ∘s one k-unit} {σ ∘s one r} (left Γ h , D.point , fst (p h))
      (wait (at base σ) (H.elim (fst (p h)))
        (flip (at base σ) (wait (at base σ) (H.elim (snd (p h))) (flip (at base σ) (q h)))))

  const-map : (σ : Sub V W) (t : KTm V) → subst σ (constant t) ≡ constant (subst σ t)
  const-map σ t rewrite under σ t = refl

  lift-delay : {t u : KTm V} → Judgment base t u → Judgment Pi (delay t) (constant u)
  lift-delay {t} {u} p {σ} {τ} h l {x} (a , b) rewrite D.sub-delay σ t | const-map τ u =
    coe Y {σ ∘s one k-unit} {push σ x} (l , D.point , a)
      (delayed (at base σ) (p h) (a , b))

  lower-delay : {t u : KTm V} → Judgment Pi (delay t) (constant u) → Judgment base t u
  lower-delay {t} {u} p {σ} {τ} h = retract (at-point {delay t} {constant u} p h)
    where
    retract : eq (at base σ) (k-app (subst σ (delay t)) k-unit)
                             (k-app (subst τ (constant u)) k-unit) →
              eq (at base σ) (subst σ t) (subst τ u)
    retract e rewrite D.sub-delay σ t | const-map τ u =
      contract (at base σ) D.point
        (both (at base σ) (J.back D.expose) (J.back D.ignore) e)
