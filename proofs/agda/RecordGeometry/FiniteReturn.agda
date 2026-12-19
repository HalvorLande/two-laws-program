{-# OPTIONS --safe --without-K #-}
module RecordGeometry.FiniteReturn where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc)

data ⊥ : Set where
absurd : ∀ {B : Set} → ⊥ → B
absurd ()

data Dec (A : Set) : Set where
  yes : A → Dec A
  no : (A → ⊥) → Dec A

data _≤_ : Nat → Nat → Set where
  z : ∀ {n} → zero ≤ n
  s : ∀ {i n} → i ≤ n → suc i ≤ suc n

weaken : ∀ {i n} → i ≤ n → i ≤ suc n
weaken z = z
weaken (s p) = s (weaken p)

data Vec (A : Set) : Nat → Set where
  [] : Vec A zero
  _∷_ : ∀ {n} → A → Vec A n → Vec A (suc n)

data _∈_ {A : Set} (x : A) : ∀ {n} → Vec A n → Set where
  here : ∀ {n} {xs : Vec A n} → x ∈ (x ∷ xs)
  there : ∀ {n y} {xs : Vec A n} → x ∈ xs → x ∈ (y ∷ xs)

module Orbit (A : Set) (eq : ∀ x y → Dec (_≡_ {A = A} x y))
             (f : A → A) (inj : ∀ {x y} → f x ≡ f y → x ≡ y) where

  -- Remove one position. No uniqueness hypothesis on the enumeration.
  record Cut {n : Nat} (x : A) (xs : Vec A (suc n)) : Set where
    constructor cut
    field
      rest : Vec A n
      keep : ∀ {y} → (y ≡ x → ⊥) → y ∈ xs → y ∈ rest

  remove : ∀ {n x} {xs : Vec A (suc n)} → x ∈ xs → Cut x xs
  remove {xs = x ∷ xs} here = cut xs λ where
    ne here → absurd (ne refl)
    ne (there p) → p
  remove {zero} (there ())
  remove {suc n} {xs = y ∷ xs} (there p) with remove p
  ... | cut ys keep = cut (y ∷ ys) λ where
    ne here → here
    ne (there q) → there (keep ne q)

  walk : Nat → A → A
  walk zero x = x
  walk (suc k) x = f (walk k x)

  comm : ∀ k x → walk k (f x) ≡ f (walk k x)
  comm zero x = refl
  comm (suc k) x rewrite comm k x = refl

  -- A bounded search either finds the target or excludes every tested time.
  data Search (goal x : A) (n : Nat) : Set where
    hit : ∀ k → suc k ≤ n → walk k x ≡ goal → Search goal x n
    miss : (∀ k → suc k ≤ n → walk k x ≡ goal → ⊥) → Search goal x n

  convert : ∀ {x goal} k → walk (suc k) x ≡ goal → walk k (f x) ≡ goal
  convert {x} k p rewrite comm k x = p

  scan : ∀ goal x n → Search goal x n
  scan goal x zero = miss λ k ()
  scan goal x (suc n) with eq x goal
  ... | yes p = hit zero (s z) p
  ... | no ne with scan goal (f x) n
  ...   | hit k le p rewrite comm k x = hit (suc k) (s le) p
  ...   | miss fail = miss λ where
    zero _ p → ne p
    (suc k) (s le) p → fail k le (convert {x} k p)

  data Return (x : A) (n : Nat) : Set where
    back : ∀ k → suc k ≤ n → walk (suc k) x ≡ x → Return x n

  -- Only the first n+1 visits need be covered by the n entries.
  recur : ∀ n (xs : Vec A n) x →
          (∀ k → k ≤ n → walk k x ∈ xs) → Return x n
  recur zero [] x covers with covers zero z
  ... | ()
  recur (suc n) xs x covers with scan x (f x) (suc n)
  ... | hit k le p rewrite comm k x = back k le p
  ... | miss fail with remove (covers zero z)
  ...   | cut ys keep = lift (recur n ys (f x) tail)
    where
      advance : ∀ k → k ≤ n → walk k (f x) ∈ xs
      advance k le rewrite comm k x = covers (suc k) (s le)
      tail : ∀ k → k ≤ n → walk k (f x) ∈ ys
      tail k le = keep (fail k (s le)) (advance k le)
      lift : Return (f x) n → Return x (suc n)
      lift (back k le p) rewrite comm (suc k) x = back k (weaken le) (inj p)
