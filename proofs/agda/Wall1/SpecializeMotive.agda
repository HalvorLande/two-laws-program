{-# OPTIONS --safe --without-K #-}

module Wall1.SpecializeMotive where

-- Invert the stock type of a single outer Unit instance. No restriction
-- on the inside of the motive, including nested binders and projections.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.GenericSubstitutionNaturality
open import Wall1.SpecializeDiamond
open import Wall1.SpecializeMaps using (apps)
import Wall1.SpecializeInert as I
import Wall1.CompositionSyntax as C
import Wall1.ConsumerSyntax as K

private variable
  V : Set
  p : V
  t : KTm V

data Mode : Set where
  bare moving frozen : Mode

spelling : V → Mode → KTm V
spelling p bare = k-var p
spelling p moving = k-lam k-unit-ty (k-app (k-var (free p)) (k-var bound))
spelling p frozen = k-lam k-unit-ty (k-app (k-var (free p)) k-unit)

target : V → KTm V
target p = k-app (k-var p) k-unit

at-point : ∀ (p : V) i → k-app (spelling p i) k-unit ≈ target p
at-point p bare = same
at-point p moving = forward (step (beta (stay _) star) stop)
at-point p frozen = forward (step (beta (stay _) star) stop)

normal : ∀ (p : V) i → Normal (spelling p i)
normal p bare ()
normal p moving (K.lam₁ ())
normal p moving (K.lam₂ (K.ap₁ ()))
normal p moving (K.lam₂ (K.ap₂ ()))
normal p frozen (K.lam₁ ())
normal p frozen (K.lam₂ (K.ap₁ ()))
normal p frozen (K.lam₂ (K.ap₂ ()))

apart : ∀ (p : V) i j → spelling p i ≡ spelling p j → i ≡ j
apart p bare bare _ = refl
apart p moving moving _ = refl
apart p frozen frozen _ = refl

-- Demand a Unit annotation only when the normal motive is a lambda.
-- This condition matters in raw syntax, where beta discards annotations.
Domain : KTm V → Set
Domain u = ∀ {A t} → u ≡ k-lam A t → A ≡ k-unit-ty

valid : ∀ (p : V) i → Domain (spelling p i)
valid p bare ()
valid p moving refl = refl
valid p frozen refl = refl

private
  fixed : Normal (target p)
  fixed (K.ap₁ ())
  fixed (K.ap₂ ())

  ret : (t : KTm (Lift V)) (p : V) → C.cut k-unit t ≡ k-var p → t ≡ k-var (free p)
  ret (k-var bound) p ()
  ret (k-var (free x)) p refl = refl

  body : (t : KTm (Lift V)) (p : V) → C.cut k-unit t ≡ target p →
         Σ Mode (λ i → k-lam k-unit-ty t ≡ spelling p i)
  body (k-var bound) p ()
  body (k-var (free x)) p ()
  body (k-app f x) p q with ret f p (get-f q)
    where
    get-f : ∀ {a b : KTm _} → k-app a b ≡ target p → a ≡ k-var p
    get-f refl = refl
  ... | refl = inspect x q
    where
    inspect : (a : KTm (Lift _)) → k-app (k-var p) (C.cut k-unit a) ≡ target p →
              Σ Mode (λ i → k-lam k-unit-ty (k-app (k-var (free p)) a) ≡ spelling p i)
    inspect (k-var bound) _ = moving , refl
    inspect (k-var (free _)) ()
    inspect k-unit _ = frozen , refl

  other : (u : KTm V) → Normal u → (I.Lambda u → K.Empty) →
          k-app u k-unit ≈ target p → u ≡ k-var p
  other u n k h = app-inj (unique norm fixed h)
    where
    norm : Normal (k-app u k-unit)
    norm = go u n k
      where
      go : ∀ (v : KTm _) → Normal v → (I.Lambda v → K.Empty) → Normal (k-app v k-unit)
      go v e l (K.ap₁ x) = e x
      go v e l (K.ap₂ ())
      go (k-lam A t) e l K.beta = l (I.lam _ _)
    app-inj : ∀ {s t : KTm _} → k-app s k-unit ≡ k-app t k-unit → s ≡ t
    app-inj refl = refl

classify : (p : V) (u : KTm V) → Normal u → Domain u →
           k-app u k-unit ≈ target p → Σ Mode (λ i → u ≡ spelling p i)
classify p (k-lam A t) n d h with d refl
... | refl = body t p (unique (I.point t (λ s → n (K.lam₂ s))) fixed
  (via (back (forward (step (beta (stay t) star) stop))) h))
classify p (k-sort i) n d h = bare , other (k-sort i) n (λ ()) h
classify p (k-var i) n d h = bare , other (k-var i) n (λ ()) h
classify p (k-global i) n d h = bare , other (k-global i) n (λ ()) h
classify p (k-pi A t) n d h = bare , other (k-pi A t) n (λ ()) h
classify p (k-sigma A t) n d h = bare , other (k-sigma A t) n (λ ()) h
classify p (k-app a b) n d h = bare , other (k-app a b) n (λ ()) h
classify p (k-pair A a b) n d h = bare , other (k-pair A a b) n (λ ()) h
classify p (k-fst a) n d h = bare , other (k-fst a) n (λ ()) h
classify p (k-snd a) n d h = bare , other (k-snd a) n (λ ()) h
classify p (k-unit-ty) n d h = bare , other (k-unit-ty) n (λ ()) h
classify p (k-unit) n d h = bare , other (k-unit) n (λ ()) h
