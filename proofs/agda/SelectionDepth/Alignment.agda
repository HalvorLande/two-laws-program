{-# OPTIONS --safe --cubical --guardedness #-}

module SelectionDepth.Alignment where

open import Cubical.Foundations.Prelude hiding (Square)
open import Cubical.Foundations.Equiv using (_≃_; isEquiv; isPropIsEquiv)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Foundations.Univalence using (ua; uaβ; ua→; ua→⁻)
open import Cubical.Foundations.HLevels using (isPropΠ; isSet→)
open import Cubical.Data.Bool using (Bool; false; true; not; notEquiv; not≢const; isSetBool)
open import Cubical.Data.Empty using (⊥) renaming (rec to absurd)
open import Cubical.Data.Sigma using (Σ≡Prop; _×_)
open import Cubical.HITs.PropositionalTruncation using (∥_∥₁; ∣_∣₁; rec; isPropPropTrunc)

-- One designated simultaneous comparison on two carriers. The target
-- has a public zero for the policy. The source has no chosen point.
Diagram : Type₁
Diagram = Σ[ X ∈ Type₀ ] (X → X)

model : Diagram
model = Bool , not

Maps : Diagram → Type₀
Maps d = fst d → Bool

-- The source and target actions are exported independently. Check
-- joint support before specializing the target to the moving action.
Commutes : (d : Diagram) → (Bool → Bool) → Maps d → Type₀
Commutes d t f = (x : fst d) → t (f x) ≡ f (snd d x)

Offers : Diagram → (Bool → Bool) → Type₀
Offers d t = Σ (Maps d) (Commutes d t)

identity : Bool → Bool
identity b = b

-- On f = id the diagonal pairs pass and a mixed pair fails, even
-- though that mixed pair admits a constant proposal.
-- No conjunction of tests looking at just one old action can do this.
no-unary-factorization :
  (L R : (Bool → Bool) → Type₀) →
  (∀ s t → Commutes (Bool , s) t identity → L s × R t) →
  (∀ s t → ∥ Offers (Bool , s) t ∥₁ →
           L s → R t → Commutes (Bool , s) t identity) → ⊥
no-unary-factorization L R split join =
  not≢const false (sym (join not identity ∣ (λ _ → false) , (λ _ → refl) ∣₁
    (fst (split not not (λ _ → refl)))
    (snd (split identity identity (λ _ → refl))) false))

Square : (d : Diagram) → Maps d → Type₀
Square d = Commutes d not

Seal : Diagram → Type₀
Seal d = Σ (Maps d) (Square d)

-- The square really is the transport check in the function family.
module Comparison {X : Type₀} (s : X ≃ X) (t : Bool ≃ Bool) (f : X → Bool) where
  family : I → Type₀
  family i = ua s i → ua t i

  Natural = Commutes (X , fst s) (fst t) f
  Check = transport (λ i → family i) f ≡ f

  encode : Natural → Check
  encode q = fromPathP {A = family}
    (ua→ {e = s} {B = λ i → ua t i} {f₀ = f} {f₁ = f}
      (λ x → toPathP {A = λ i → ua t i} (uaβ t (f x) ∙ q x)))

  decode : Check → Natural
  decode p x = sym (uaβ t (f x)) ∙
    fromPathP {A = λ i → ua t i}
      (ua→⁻ {e = s} {B = λ i → ua t i} {f₀ = f} {f₁ = f}
        (toPathP {A = family} p) x)

  exact : Natural ≃ Check
  exact = isoToEquiv (iso encode decode
    (λ _ → isSet→ isSetBool _ _ _ _)
    (λ _ → isPropΠ (λ _ → isSetBool _ _) _ _))

-- A site is merely a copy of the model. A chosen identification
-- would already tell us which element to send to zero.
Site : Type₁
Site = Σ[ d ∈ Diagram ] ∥ model ≡ d ∥₁

standard : Site
standard = model , ∣ refl ∣₁

Carrier : Site → Type₀
Carrier h = fst (fst h)

-- Transport a property from the displayed model without choosing coordinates.
atSite : (P : Diagram → Type₀) → (∀ d → isProp (P d)) →
         P model → (h : Site) → P (fst h)
atSite P prop proof (d , t) = rec (prop d) (λ p → subst P p proof) t

-- The source action at every site can be used in Comparison.exact.
source : (h : Site) → Carrier h ≃ Carrier h
source h = snd (fst h) , atSite (λ d → isEquiv (snd d))
  (λ d → isPropIsEquiv (snd d)) (snd notEquiv) h

-- A concrete swap is a loop of the *input diagram*. It does not
-- relabel the target. Any uniform choice must commute with this loop.
turn : model ≡ model
turn i = ua notEquiv i , encodePath i
  where
  encodePath : PathP (λ j → ua notEquiv j → ua notEquiv j) not not
  encodePath = toPathP (Comparison.encode notEquiv notEquiv not (λ _ → refl))

loop : standard ≡ standard
loop i = turn i , isProp→PathP {B = λ j → ∥ model ≡ turn j ∥₁}
                       (λ _ → isPropPropTrunc) ∣ refl ∣₁ ∣ refl ∣₁ i

no-origin : ((h : Site) → Carrier h) → ⊥
no-origin point = not≢const (point standard)
  (sym (uaβ notEquiv (point standard)) ∙
   fromPathP {A = λ i → ua notEquiv i} (λ i → point (loop i)))

-- Coordinates are used only to prove two uniqueness properties.
-- For each bit b, row b is the unique alignment sending b to zero.
row : Bool → Seal model
row false = (λ x → x) , (λ _ → refl)
row true  = not , (λ _ → refl)

zero-at : (b : Bool) → fst (row b) b ≡ false
zero-at false = refl
zero-at true = refl

classified : (a : Seal model) → row (fst a false) ≡ a
classified (f , q) = Σ≡Prop (λ _ → isPropΠ (λ _ → isSetBool _ _))
  (funExt (λ { false → first (f false) ; true → second (f false) ∙ q false }))
  where
  first : (b : Bool) → fst (row b) false ≡ b
  first false = refl
  first true = refl
  second : (b : Bool) → fst (row b) true ≡ not b
  second false = refl
  second true = refl

Origin : (d : Diagram) → Seal d → Type₀
Origin d a = Σ[ x ∈ fst d ] fst a x ≡ false

Alignment : (d : Diagram) → fst d → Type₀
Alignment d x = Σ[ a ∈ Seal d ] fst a x ≡ false

unique-origin : (h : Site) (a : Seal (fst h)) → isContr (Origin (fst h) a)
unique-origin = atSite (λ d → ∀ a → isContr (Origin d a))
  (λ _ → isPropΠ (λ _ → isPropIsContr))
  (λ a → subst (λ z → isContr (Origin model z)) (classified a) (each (fst a false)))
  where
  each : (b : Bool) → isContr (Origin model (row b))
  each false = (false , refl) , λ where
    (false , p) → Σ≡Prop (λ _ → isSetBool _ _) refl
    (true , p) → absurd (not≢const false p)
  each true = (true , refl) , λ where
    (false , p) → absurd (not≢const false p)
    (true , p) → Σ≡Prop (λ _ → isSetBool _ _) refl

unique-alignment : (h : Site) (x : Carrier h) → isContr (Alignment (fst h) x)
unique-alignment = atSite (λ d → ∀ x → isContr (Alignment d x))
  (λ _ → isPropΠ (λ _ → isPropIsContr)) each
  where
  determined : (b x : Bool) → fst (row b) x ≡ false → x ≡ b
  determined false false _ = refl
  determined false true p = absurd (not≢const false p)
  determined true false p = absurd (not≢const false p)
  determined true true _ = refl

  each : (x : Bool) → isContr (Alignment model x)
  each x = (row x , zero-at x) , λ { (a , p) →
    Σ≡Prop (λ _ → isSetBool _ _)
      (cong row (determined (fst a false) x (cong (λ z → fst z x) (classified a) ∙ p))
       ∙ classified a) }

-- Exact amount of data needed to choose a seal, uniformly in the site.
origins : (h : Site) → Seal (fst h) ≃ Carrier h
origins h = isoToEquiv (iso read write
  (λ x → cong fst (snd (unique-origin h (write x)) (x , snd (align x))))
  (λ a → cong fst (snd (unique-alignment h (read a)) (a , snd (origin a)))))
  where
  origin : (a : Seal (fst h)) → Origin (fst h) a
  origin a = fst (unique-origin h a)
  align : (x : Carrier h) → Alignment (fst h) x
  align x = fst (unique-alignment h x)
  read : Seal (fst h) → Carrier h
  read a = fst (origin a)
  write : Carrier h → Seal (fst h)
  write x = fst (align x)

available : (h : Site) → ∥ Seal (fst h) ∥₁
available = atSite (λ d → ∥ Seal d ∥₁) (λ _ → isPropPropTrunc) ∣ row false ∣₁

no-section : ((h : Site) → Seal (fst h)) → ⊥
no-section pick = no-origin (λ h → fst (origins h) (pick h))

-- A policy for the generic comparison, even if required to return
-- a result only for productive inputs, would restrict to this family.
no-generic-choice :
  ((d : Diagram) (s : isEquiv (snd d)) (t : Bool ≃ Bool) →
    ∥ Offers d (fst t) ∥₁ → Offers d (fst t)) → ⊥
no-generic-choice choose =
  no-section λ h → choose (fst h) (snd (source h)) notEquiv (available h)
