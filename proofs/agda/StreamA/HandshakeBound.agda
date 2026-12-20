{-# OPTIONS --safe --without-K #-}
module StreamA.HandshakeBound where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Bool using (Bool; true; false)

data Void : Set where

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl p = p

cong : ∀ {A B : Set} (g : A → B) {x y} → x ≡ y → g x ≡ g y
cong g refl = refl

-- An extra transcript alongside the entire foreign word alphabet.
data Extra (X : Set) : Set where
  old : X → Extra X
  new : Extra X

module Bound {X M : Set} (c : X → X) (d : M → M)
  (inv : ∀ x → c (c x) ≡ x) (free : ∀ m → m ≡ d m → Void)
  (ok : X → X → M → Set)
  (anon : ∀ x y m → ok x y m → ok y x m)
  (cov : ∀ x y m → ok x y m → ok (c x) (c y) (d m))
  (read : X → M → X)
  (sound : ∀ x y m → ok x y m → read x m ≡ y)
  (x : X) (pick : X → M) (has : ∀ y → ok x y (pick y)) where

  -- pick witnesses nonempty fibres at this x. It need not be symmetric.
  special : M
  special = pick (c x)

  partner : ok x (c x) (d special)
  partner = move (c (c x)) (inv x)
    (anon (c x) (c (c x)) (d special) (cov x (c x) special (has (c x))))
    where
    move : ∀ z → z ≡ x → ok z (c x) (d special) → ok x (c x) (d special)
    move .x refl h = h

  code : Extra X → M
  code (old y) = pick y
  code new = d special

  decoded : ∀ y → read x (pick y) ≡ y
  decoded y = sound x y (pick y) (has y)

  fresh : ∀ y → pick y ≡ d special → Void
  fresh y e = free special (trans (cong pick (sym same)) e)
    where
    same : y ≡ c x
    same = trans (sym (decoded y))
      (trans (cong (read x) e) (sound x (c x) (d special) partner))

  inject : ∀ i j → code i ≡ code j → i ≡ j
  inject (old u) (old v) e = cong old
    (trans (sym (decoded u)) (trans (cong (read x) e) (decoded v)))
  inject (old u) new e with fresh u e
  ... | ()
  inject new (old v) e with fresh v (sym e)
  ... | ()
  inject new new e = refl

-- Matching code. One shared bit r heads the word. These pointwise
-- identities apply to every position with the same r.
neg : Bool → Bool
neg false = true
neg true = false

mask : Bool → Bool → Bool → Bool
mask false false y = y
mask false true y = neg y
mask true false y = neg y
mask true true y = y

recover : ∀ r x y → mask r x (mask r x y) ≡ y
recover false false y = refl
recover false true false = refl
recover false true true = refl
recover true false false = refl
recover true false true = refl
recover true true y = refl

anonymous : ∀ r x y → mask r x y ≡ mask r y x
anonymous false false false = refl
anonymous false false true = refl
anonymous false true false = refl
anonymous false true true = refl
anonymous true false false = refl
anonymous true false true = refl
anonymous true true false = refl
anonymous true true true = refl

covariant : ∀ r x y → mask (neg r) (neg x) (neg y) ≡ neg (mask r x y)
covariant false false y = refl
covariant false true y = refl
covariant true false y = refl
covariant true true y = refl
