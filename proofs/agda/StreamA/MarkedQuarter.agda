{-# OPTIONS --safe --without-K #-}
module StreamA.MarkedQuarter where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import LawV2.SelfContainmentGenerativity using (cong)
open import Wall1.FlatIndependence using (History; independence)

-- The four indices are a multiplicity annotation on the two eligible
-- fresh bits. No probability or sector selector is added to the ledger.
data Label : Set where
  win miss1 miss2 miss3 : Label

read : Label → Bool
read win = true
read miss1 = false
read miss2 = false
read miss3 = false

record Mark (f : Nat → Bool) : Set where
  field
    legal : History f
    lift : Nat → Label
    exact : ∀ n → read (lift n) ≡ f n

any-mark : ∀ f → Mark f
any-mark f = record { legal = independence f ; lift = λ i → pick (f i)
                    ; exact = λ i → ok (f i) }
  where
  pick : Bool → Label
  pick true = win
  pick false = miss1
  ok : ∀ b → read (pick b) ≡ b
  ok true = refl
  ok false = refl

period : Nat → Bool
period zero = true
period (suc zero) = false
period (suc (suc zero)) = false
period (suc (suc (suc zero))) = false
period (suc (suc (suc (suc n)))) = period n

blank : Nat → Bool
blank _ = false

bit : Bool → Nat
bit true = 1
bit false = 0

-- Number of successes in the first 4*n trials, removing the first
-- block at each recursive step.
hits : (Nat → Bool) → Nat → Nat
hits f zero = 0
hits f (suc n) = bit (f 0) + (bit (f 1) + (bit (f 2) +
                 (bit (f 3) + hits (λ i → f (4 + i)) n)))

exact-quarter : ∀ n → hits period n ≡ n
exact-quarter zero = refl
exact-quarter (suc n) = cong suc (exact-quarter n)

never-hits : ∀ n → hits blank n ≡ 0
never-hits zero = refl
never-hits (suc n) = never-hits n

data Void : Set where

-- Raw fixed-width words have no fixed point under componentwise flip.
neg : Bool → Bool
neg true = false
neg false = true

apart : ∀ b → b ≡ neg b → Void
apart true ()
apart false ()

free : ∀ {I : Set} (i : I) (w : I → Bool) →
       (∀ j → w j ≡ neg (w j)) → Void
free i w p = apart (w i) (p i)

-- A different action on the very same two-bit alphabet.
data Pair : Set where
  pair : Bool → Bool → Pair

turn : Pair → Pair
turn (pair a b) = pair (neg b) (neg a)

sumCode : Bool → Bool → Pair
sumCode false false = pair false false
sumCode true true = pair true true
sumCode false true = pair false true
sumCode true false = pair false true

natural : ∀ a b → sumCode (neg a) (neg b) ≡ turn (sumCode a b)
natural false false = refl
natural false true = refl
natural true false = refl
natural true true = refl

neutral : sumCode false true ≡ turn (sumCode false true)
neutral = refl
