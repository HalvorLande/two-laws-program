{-# OPTIONS --safe --cubical --guardedness #-}

module Wall1.LocalClassification where

-- A pointed 1-type with one marked return. When does the local check
-- on that return suffice to execute a global choice for every set client?
-- Keep the client's value, not just a proof that some choice exists.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Foundations.Path using (compPath→Square)
open import Cubical.Foundations.Equiv using (_≃_; fiber; isEquiv)
open import Cubical.Foundations.Isomorphism using (iso; isoToIsEquiv)
open import Cubical.Foundations.Univalence using (ua→; uaβ)
open import Cubical.Data.Sigma using (Σ≡Prop)
open import Cubical.Data.Int using (ℤ; pos; sucℤ; predℤ; sucPred; predSuc; isSetℤ)
open import Cubical.Data.Bool using (Bool; false; not; notEquiv)
open import Cubical.Data.Nat.Base using (zero)
open import Cubical.Functions.Fibration using (fiber≡)
import Cubical.HITs.S1.Base as S
open import Cubical.HITs.Delooping.Two.Properties using (module Embed)
import Cubical.HITs.Delooping.Two.Base as Z
import Wall1.Involution as I2

Local : {B : Type₀} (b : B) → b ≡ b → Type₁
Local {B} b p = (P : B → Type₀) → ((y : B) → isSet (P y)) →
                (v : P b) → subst P p v ≡ v →
                Σ[ f ∈ ((y : B) → P y) ] (f b ≡ v)

-- Endpoints plus one commuting square, without quantifying over maps
-- of classifying spaces. Extra states in the client are harmless.
record Meter {B : Type₀} (b : B) (p : b ≡ b)
             (X : Type₀) (step : X → X) : Type₁ where
  field
    D : B → Type₀
    sets : (y : B) → isSet (D y)
    put : X → D b
    faithful : (x y : X) → put x ≡ put y → x ≡ y
    advance : (x : X) → subst D p (put x) ≡ put (step x)

-- No generation, connectedness or uniqueness hypothesis on the target.
-- F marks a proposed model of the observed local event in B.
module Recognition {A B : Type₀} (a : A) (g : a ≡ a)
       (connected : (P : A → Type₀) → ((x : A) → isProp (P x)) →
                    P a → (x : A) → P x)
       (small : isGroupoid A) (bounded : isGroupoid B) (F : A → B) where

  Injective : (x y : A) → Type₀
  Injective x y = (u v : x ≡ y) → cong F u ≡ cong F v → u ≡ v

  prop : (x y : A) → isProp (Injective x y)
  prop x y = isPropΠ3 λ u v _ → small x y u v

  spread : Injective a a → (x y : A) → Injective x y
  spread inj = connected (λ x → ∀ y → Injective x y) (λ x → isPropΠ (prop x))
                         (connected (Injective a) (prop a) inj)

  -- Paths in a fiber are lifts of prescribed paths in B.
  test-small : Injective a a → (y : B) → isSet (fiber F y)
  test-small inj y u v = subst isProp (sym (fiber≡ {f = F} u v)) lifts
    where
    lifts : isProp (fiber (cong F) (snd u ∙∙ refl ∙∙ sym (snd v)))
    lifts (p , h) (q , k) = Σ≡Prop (λ t → bounded _ _ (cong F t) _)
                                    (spread inj (fst u) (fst v) p q (h ∙ sym k))

  -- Only one application of Local is needed, to the fiber family of F.
  -- Its fixed point comes directly from the marked edge of the source.
  force : Injective a a → Local (F a) (cong F g) → isEquiv F
  force inj local = isoToIsEquiv (iso F (λ y → fst (s y)) (λ y → snd (s y))
                                     (λ x → cong fst (agree x)))
    where
    P = fiber F
    k : (x : A) → P (F x)
    k x = x , refl
    glue = local P (test-small inj) (k a) (fromPathP (λ i → k (g i)))
    s = fst glue
    agree : (x : A) → s (F x) ≡ k x
    agree = connected (λ x → s (F x) ≡ k x)
                      (λ x → test-small inj (F x) _ _) (snd glue)

  -- A client that faithfully records the source's regular action at
  -- its base point establishes the required injectivity of loop maps.
  module Detect (H : A → Type₀) (h : H a)
         (separate : (p q : a ≡ a) → subst H p h ≡ subst H q h → p ≡ q)
         (D : B → Type₀) (tag : (x : A) → H x → D (F x))
         (faithful : (x y : H a) → tag a x ≡ tag a y → x ≡ y) where
    natural : (x : A) (p : a ≡ x) →
              tag x (subst H p h) ≡ subst D (cong F p) (tag a h)
    natural x p = J (λ y q → tag y (subst H q h) ≡ subst D (cong F q) (tag a h))
      (cong (tag a) (substRefl {B = H} {x = a} h)
       ∙ sym (substRefl {B = D} {x = F a} (tag a h))) p

    inject : Injective a a
    inject p q e = separate p q (faithful _ _
      (natural a p ∙ cong (λ r → subst D r (tag a h)) e ∙ sym (natural a q)))

module Occurrence where
  open S using (S¹; base; loop; helix)

  local : Local base loop
  local P sets v h = f , refl
    where
    f : (x : S¹) → P x
    f base = v
    f (loop i) = toPathP {A = λ i → P (loop i)} h i

  shift : ℤ ≃ ℤ
  shift = sucℤ , isoToIsEquiv (iso sucℤ predℤ sucPred predSuc)

  meter : Meter base loop ℤ sucℤ
  meter = record { D = helix
                 ; sets = S.toPropElim (λ x → isPropIsSet) isSetℤ
                 ; put = λ x → x
                 ; faithful = λ x y e → e
                 ; advance = uaβ shift }

  module Target {B : Type₀} (b : B) (p : b ≡ b) (bound : isGroupoid B)
                (m : Meter b p ℤ sucℤ) where
    open Meter m

    F : S¹ → B
    F base = b
    F (loop i) = p i

    tag : (z : S¹) → helix z → D (F z)
    tag base = put
    tag (loop i) = ua→ {e = shift} {B = λ j → D (p j)} {f₀ = put} {f₁ = put}
                       (λ x → toPathP (advance x)) i

    module R = Recognition base loop (λ P → S.toPropElim {B = P})
      (λ x y → S.toPropElim2 {B = λ u v → isSet (u ≡ v)}
        (λ _ _ → isPropIsSet) S.isSetΩS¹ x y) bound F
    module Probe = R.Detect helix (pos zero)
      (λ u v h → sym (S.decodeEncode base u) ∙ cong S.intLoop h ∙ S.decodeEncode base v)
      D tag faithful

    classify : Local b p → S¹ ≃ B
    classify l = F , R.force Probe.inject l

module Permutation where
  open Z using (Bℤ₂; base; loop; loop²; trunc)
  open Embed using (El; Code)

  -- When the fibers are sets, the relation square needs no extra data.
  glue : (P : Bℤ₂ → Type₀) → ((x : Bℤ₂) → isSet (P x)) → (v : P base) →
         PathP (λ i → P (loop i)) v v → (x : Bℤ₂) → P x
  glue P sets v h = Z.Elim.elim P v h
    (isSet→SquareP (λ i j → sets (loop² i j)) h refl refl h)
    (isOfHLevel→isOfHLevelDep 3 (λ x → isSet→isGroupoid (sets x)))

  local : Local base loop
  local P sets v h = glue P sets v (toPathP h) , refl

  connected : (P : Bℤ₂ → Type₀) → ((x : Bℤ₂) → isProp (P x)) →
              P base → (x : Bℤ₂) → P x
  connected P prop v = glue P (λ x → isProp→isSet (prop x)) v
                                (isProp→PathP (λ i → prop (loop i)) v v)

  meter : Meter base loop Bool not
  meter = record { D = El ; sets = λ x → snd (Code x)
                 ; put = λ x → x ; faithful = λ x y e → e
                 ; advance = I2.Coherent.execute }

  module Target {B : Type₀} (b : B) (p : b ≡ b) (bound : isGroupoid B)
                (law : p ∙ p ≡ refl) (m : Meter b p Bool not) where
    open Meter m

    F : Bℤ₂ → B
    F = Z.Elim.rec b p (compPath→Square (sym (rUnit refl) ∙ sym law)) bound

    tag : (z : Bℤ₂) → El z → D (F z)
    tag = glue (λ z → El z → D (F z)) (λ z → isSetΠ (λ _ → sets (F z))) put
      (ua→ {e = notEquiv} {B = λ j → D (p j)} {f₀ = put} {f₁ = put}
           (λ x → toPathP (advance x)))

    module R = Recognition base loop connected trunc bound F
    module Probe = R.Detect El false
      (λ u v h → sym (I2.Coherent.recover base u)
       ∙ cong I2.Coherent.name h ∙ I2.Coherent.recover base v) D tag faithful

    classify : Local b p → Bℤ₂ ≃ B
    classify l = F , R.force Probe.inject l
