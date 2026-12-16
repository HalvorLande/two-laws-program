{-# OPTIONS --safe --without-K #-}

module Wall1.GenericCall where

-- Stock beta and projections only. The three entries of the source
-- telescope are exactly the inputs to the opaque application. There
-- are no extra fields in Source to be recovered by inspecting syntax.
open import Agda.Builtin.Equality using (_≡_; refl)
open import LawV2.GenericSubstitutionNaturality
open import Wall1.ForkFactor using (Slot; P; m)
open import Wall1.SpecializeDiamond
open import Wall1.SpecializeMaps using (_≃_; apps; replace; Image; image; nf; normal; correct)
open import Wall1.ForkLift using (to-normal)
import Wall1.ConsumerSyntax as K

private variable
  V W : Set
  a b c z : KTm V

Source = Lift Slot

entries : KTm V → KTm V → KTm V → Sub Source V
entries p d x (free P) = p
entries p d x (free m) = d
entries p d x bound = x

observe query method : Sub Source V → KTm V
observe σ = K.use (σ (free P)) (σ (free m)) (σ bound)
query σ = k-app (σ (free P)) (σ bound)
method σ = k-app (σ (free P)) k-unit

change : (ρ : Sub V W) (σ : Sub Source V) → subst ρ (observe σ) ≡ observe (ρ ∘s σ)
change ρ σ = refl

change-query : (ρ : Sub V W) (σ : Sub Source V) → subst ρ (query σ) ≡ query (ρ ∘s σ)
change-query ρ σ = refl

change-method : (ρ : Sub V W) (σ : Sub Source V) → subst ρ (method σ) ≡ method (ρ ∘s σ)
change-method ρ σ = refl

-- A total decoder. Its fallback is irrelevant on the claimed domain.
extract : KTm V → Sub Source V
extract (k-app (k-app (k-app (k-global 0) p) d) x) = entries p d x
extract _ = λ _ → k-unit

data Exposes {V : Set} (p d x : KTm V) : KTm V → Set where
  show : ∀ {q e y} → p ↠ q → d ↠ e → x ↠ y → Exposes p d x (K.use q e y)

unpack : K.use a b c ↠ z → Exposes a b c z
unpack stop = show stop stop stop
unpack (step (app (app (app glob h) k) l) r) with unpack r
... | show u v w = show (step h u) (step k v) (step l w)

recover : (σ : Sub Source V) → observe σ ↠ z → (i : Source) → σ i ↠ extract z i
recover σ h i with unpack h
... | show u v w with i
...   | free P = u
...   | free m = v
...   | bound = w

rebuild : (σ : Sub Source V) → observe σ ↠ z → observe (extract z) ≡ z
rebuild σ h with unpack h
... | show _ _ _ = refl

-- Every common reduct contains a common reduct at each slot. These
-- two directions have no normality or typing hypotheses.
reflect : (σ τ : Sub Source V) → observe σ ≈ observe τ → σ ≃ τ
reflect σ τ (meet z h k) i = meet (extract z i) (recover σ h i) (recover τ k i)

preserve : (σ τ : Sub Source V) → σ ≃ τ → observe σ ≈ observe τ
preserve σ τ h = apps (apps (apps same (h (free P))) (h (free m))) (h bound)

all-queries : (σ τ : Sub Source V) → observe σ ≈ observe τ →
              (t : KTm Source) → subst σ t ≈ subst τ t
all-queries σ τ h = replace (reflect σ τ h)

same-query : (σ τ : Sub Source V) → observe σ ≈ observe τ → query σ ≈ query τ
same-query σ τ h = all-queries σ τ h (query id-sub)

same-method : (σ τ : Sub Source V) → observe σ ≈ observe τ → method σ ≈ method τ
same-method σ τ h = all-queries σ τ h (method id-sub)

-- Paths can start in different intermediate contexts. Equality tests
-- the composite maps, with no assertion about equality of the paths.
composites : ∀ {U} (ρ : Sub U W) (σ : Sub Source U) (λ′ : Sub V W) (τ : Sub Source V) →
             subst ρ (observe σ) ≈ subst λ′ (observe τ) → (ρ ∘s σ) ≃ (λ′ ∘s τ)
composites ρ σ λ′ τ = reflect (ρ ∘s σ) (λ′ ∘s τ)

-- The replay needs just the visible reduct and a new three-slot term.
-- This recovers a stock conversion class, not a historic derivation.
replay : KTm V → KTm Source → KTm V
replay z = subst (extract z)

on-reduct : (σ : Sub Source V) → observe σ ↠ z → (t : KTm Source) → subst σ t ≈ replay z t
on-reduct σ h = replace (λ i → forward (recover σ h i))

normal-call : Normal a → Normal b → Normal c → Normal (K.use a b c)
normal-call h k l (K.ap₁ (K.ap₁ (K.ap₁ ())))
normal-call h k l (K.ap₁ (K.ap₁ (K.ap₂ x))) = h x
normal-call h k l (K.ap₁ (K.ap₂ x)) = k x
normal-call h k l (K.ap₂ x) = l x

private
  recovered-normal : Exposes a b c z → Normal z → (i : Source) → Normal (extract z i)
  recovered-normal (show _ _ _) e (free P) h = e (K.ap₁ (K.ap₁ (K.ap₂ h)))
  recovered-normal (show _ _ _) e (free m) h = e (K.ap₁ (K.ap₂ h))
  recovered-normal (show _ _ _) e bound h = e (K.ap₂ h)

-- A normal representative for the whole exists exactly when the
-- three images admit normal representatives. No global normalization.
components : (σ : Sub Source V) → Image (observe σ) → (i : Source) → Image (σ i)
components σ v i = image (extract (nf v) i)
  (recovered-normal (unpack h) (normal v) i) (forward (recover σ h i))
  where h = to-normal (normal v) (correct v)

combine : (σ : Sub Source V) → ((i : Source) → Image (σ i)) → Image (observe σ)
combine σ h = image (observe (λ i → nf (h i)))
  (normal-call (normal (h (free P))) (normal (h (free m))) (normal (h bound)))
  (preserve σ (λ i → nf (h i)) (λ i → correct (h i)))

on-normal : (σ : Sub Source V) → (v : Image (observe σ)) →
            (t : KTm Source) → subst σ t ≈ replay (nf v) t
on-normal σ v = on-reduct σ (to-normal (normal v) (correct v))
