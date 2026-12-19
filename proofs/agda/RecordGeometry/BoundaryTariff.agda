{-# OPTIONS --safe --without-K #-}

module RecordGeometry.BoundaryTariff where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import LawV2.SelfContainmentGenerativity
  using (_×_; _,_; _⊎_; inl; inr; _≤_; z≤n; s≤s; ≤-trans; ≤-refl; cong; ⊥)
open import RecordGeometry.PartnerBudget using (Layers; standing)

private
  variable a b c d : Nat

  up : ∀ n → n ≤ suc n
  up zero = z≤n
  up (suc n) = s≤s (up n)

  add : a ≤ b → c ≤ d → a + c ≤ b + d
  add {b = zero} z≤n q = q
  add {b = suc n} z≤n q = ≤-trans (add {b = n} z≤n q) (up _)
  add (s≤s p) q = s≤s (add p q)

  shift : ∀ a b → a + suc b ≡ suc (a + b)
  shift zero b = refl
  shift (suc a) b = cong suc (shift a b)

  swap : ∀ a b c → a + (b + c) ≡ b + (a + c)
  swap zero b c = refl
  swap (suc a) b c rewrite swap a b c | shift b (a + c) = refl

  next : ∀ k n → k * suc n ≡ k + k * n
  next zero n = refl
  next (suc k) n rewrite next k n | swap n k (k * n) = refl

  nil : ∀ k → k * 0 ≡ 0
  nil zero = refl
  nil (suc k) = nil k

-- T is a common boundary tariff in affordable slots. It may price
-- a whole batch. A separate installation balance S can depend on the trip.
module Split (T : Nat → Nat) (empty : T 0 ≡ 0)
             (split : ∀ n → T (suc n) ≤ T 1 + T n) where

  linear : ∀ n → T n ≤ T 1 * n
  linear zero rewrite empty | nil (T 1) = z≤n
  linear (suc n) rewrite next (T 1) n =
    ≤-trans (split n) (add ≤-refl (linear n))

  confined : ∀ S h d →
    (∀ m → Σ Nat (λ b → (b ≤ T m + S) × Layers m h d b)) →
    d ≤ T 1 + h
  confined S h d paid = standing S (T 1) h d witness
    where
    witness : ∀ m → Σ Nat (λ b → (b ≤ T 1 * m + S) × Layers m h d b)
    witness m with paid m
    ... | b , price , cuts = b , ≤-trans price (add (linear m) ≤-refl) , cuts

private
  order : ∀ m n → (m ≤ n) ⊎ (n ≤ m)
  order zero n = inl z≤n
  order (suc m) zero = inr z≤n
  order (suc m) (suc n) with order m n
  ... | inl p = inl (s≤s p)
  ... | inr p = inr (s≤s p)

  left : a ≤ b → ∀ n → a * n ≤ b * n
  left z≤n n = z≤n
  left (s≤s p) n = add ≤-refl (left p n)

  right : ∀ n → a ≤ b → n * a ≤ n * b
  right zero p = z≤n
  right (suc n) p = add p (right n p)

  pad : ∀ m n → m ≤ m + n
  pad zero n = z≤n
  pad (suc m) n = s≤s (pad m n)

-- Without split, a route-blind tariff T(m) = m² and one deposit c²
-- cover every prefix of an arbitrary service costing c slots per use.
-- This checks funding only. The protocol is specified in the note.
funded : ∀ c m → c * m ≤ m * m + c * c
funded c m with order c m
... | inl p = ≤-trans (left p m) (pad (m * m) (c * c))
... | inr p = ≤-trans (right c p) (add {a = 0} {b = m * m} z≤n ≤-refl)

square : Nat → Nat
square n = n * n

premium : square 2 ≤ square 1 + square 1 → ⊥
premium (s≤s (s≤s ()))
