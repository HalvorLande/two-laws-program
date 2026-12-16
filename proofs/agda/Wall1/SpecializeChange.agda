{-# OPTIONS --safe --without-K #-}

module Wall1.SpecializeChange where

-- What information about a motive is preserved by a later family?
-- Read the actual three images, with no eta conversion.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.GenericSubstitutionNaturality
open import Wall1.SpecializeDiamond
open import Wall1.SpecializeMaps hiding (normal)
open import Wall1.SpecializeChain using (redex; normal-call)
open import Wall1.SpecializeMotive hiding (normal)
import Wall1.ConsumerSyntax as K
import Wall1.ConsumerReplay as R
import Wall1.CompositionSyntax as C
import Wall1.SpecializeInert as I

private variable
  V W : Set
  a b : KTm V

actual : KTm V → Mode → KTm V
actual h bare = h
actual h moving = K.expand h
actual h frozen = k-lam k-unit-ty (k-app (C.up h) k-unit)

subst-law : (σ : Sub V W) (p : V) (d : Mode) → subst σ (spelling p d) ≡ actual (σ p) d
subst-law σ p bare = refl
subst-law σ p moving = refl
subst-law σ p frozen = refl

changed : a ≈ b → (d : Mode) → actual a d ≈ actual b d
changed h bare = h
changed h moving = respect (λ p → lam unitTy (app (ren free p) var)) h
changed h frozen = respect (λ p → lam unitTy (app (ren free p) star)) h

wk : Normal a → Normal (C.up a)
wk {a = a} h = cast (trans (sym (subst-rename-fusion id-sub free a)) (subst-id _))
  (I.preserve {σ = id-sub ∘ free} (λ x → I.name _) a h)
  where
  cast : ∀ {x y : KTm _} → x ≡ y → Normal x → Normal y
  cast refl q = q

-- An neutral head in normal form need not be a variable.
module Opaque (h : KTm V) (n : Normal h) (neutral : I.Lambda h → K.Empty) where
  private
    invert : (u : KTm V) → I.Lambda (C.up u) → I.Lambda u
    invert (k-lam A t) _ = I.lam _ _
    invert (k-sort _) ()
    invert (k-var _) ()
    invert (k-global _) ()
    invert (k-pi _ _) ()
    invert (k-sigma _ _) ()
    invert (k-app _ _) ()
    invert (k-pair _ _ _) ()
    invert (k-fst _) ()
    invert (k-snd _) ()
    invert (k-unit-ty) ()
    invert (k-unit) ()

    app-normal : ∀ {g x : KTm (Lift V)} → Normal g → (I.Lambda g → K.Empty) →
                 Normal x → Normal (k-app g x)
    app-normal ng l nx (K.ap₁ p) = ng p
    app-normal ng l nx (K.ap₂ p) = nx p
    app-normal ng l nx K.beta = l (I.lam _ _)

    impossible : ∀ {A : Set} → K.Empty → A
    impossible ()

  clean : ∀ d → Normal (actual h d)
  clean bare = n
  clean moving (K.lam₁ ())
  clean moving (K.lam₂ p) = app-normal (wk n) (neutral ∘ invert h) (λ ()) p
  clean frozen (K.lam₁ ())
  clean frozen (K.lam₂ p) = app-normal (wk n) (neutral ∘ invert h) (λ ()) p

  from-eq : ∀ {s A : KTm V} {u} → s ≡ k-lam A u → I.Lambda s
  from-eq refl = I.lam _ _

  distinguish : ∀ i j → actual h i ≡ actual h j → i ≡ j
  distinguish bare bare _ = refl
  distinguish bare moving e = impossible (neutral (from-eq e))
  distinguish bare frozen e = impossible (neutral (from-eq e))
  distinguish moving bare e = impossible (neutral (from-eq (sym e)))
  distinguish frozen bare e = impossible (neutral (from-eq (sym e)))
  distinguish moving moving _ = refl
  distinguish frozen frozen _ = refl

-- For a lambda, both the neutral spelling and its eta expansion
-- reduce to the same lambda. Freezing the input evaluates at point.
project : KTm (Lift V) → KTm (Lift V)
project t = C.up (C.cut k-unit t)

constant : (t : KTm (Lift V)) → t ≡ project t → Σ _ (λ A → t ≡ C.up A)
constant t e = C.cut k-unit t , e

unmoved : (A : KTm V) → C.up A ≡ project (C.up A)
unmoved A = cong C.up (sym (C.drop k-unit A))

bit : Mode → Bool
bit bare = false
bit moving = false
bit frozen = true

module Body (t : KTm (Lift V)) (n : Normal t) where
  h = k-lam k-unit-ty t

  value : Bool → KTm V
  value false = h
  value true = k-lam k-unit-ty (project t)

  normal : ∀ d → Normal (value d)
  normal false (K.lam₁ ())
  normal false (K.lam₂ s) = n s
  normal true (K.lam₁ ())
  normal true (K.lam₂ s) = wk (I.point t n) s

  answer : ∀ d → actual h d ≈ value (bit d)
  answer bare = same
  answer moving = forward (step (embed (R.absorb t)) stop)
  answer frozen = via (forward (step (lam unitTy (beta (stay _) star)) stop))
    (by-eq (cong (k-lam k-unit-ty) (sym (C.cut-rename free k-unit t))))

  different : (t ≡ project t → K.Empty) → ∀ i j → value i ≡ value j → i ≡ j
  different neq false false e = refl
  different neq true true e = refl
  different neq false true e with neq (body-eq e)
    where
    body-eq : ∀ {a b : KTm (Lift V)} → k-lam k-unit-ty a ≡ k-lam k-unit-ty b → a ≡ b
    body-eq refl = refl
  ... | ()
  different neq true false e with neq (body-eq (sym e))
    where
    body-eq : ∀ {a b : KTm (Lift V)} → k-lam k-unit-ty a ≡ k-lam k-unit-ty b → a ≡ b
    body-eq refl = refl
  ... | ()

  erased : t ≡ project t → ∀ d → actual h d ≈ h
  erased e bare = same
  erased e moving = answer moving
  erased e frozen = via (answer frozen) (by-eq (cong (k-lam k-unit-ty) (sym e)))
