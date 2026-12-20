{-# OPTIONS --safe --without-K #-}
module StreamA.EscrowExposure where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.Equality using (_≡_; refl)

infix 4 _≤_
data _≤_ : Nat → Nat → Set where
  z≤ : ∀ {n} → 0 ≤ n
  ss : ∀ {m n} → m ≤ n → suc m ≤ suc n

-- At one deadline, only already spendable receipts count.
need : Nat → Nat → Nat
need zero r = 0
need (suc d) zero = suc d
need (suc d) (suc r) = need d r

necessary : ∀ d r c → d ≤ r + c → need d r ≤ c
necessary zero r c _ = z≤
necessary (suc d) zero c p = p
necessary (suc d) (suc r) c (ss p) = necessary d r c p

sufficient : ∀ d r c → need d r ≤ c → d ≤ r + c
sufficient zero r c _ = z≤
sufficient (suc d) zero c p = p
sufficient (suc d) (suc r) c p = ss (sufficient d r c p)

atomic : ∀ n → need n n ≡ 0
atomic zero = refl
atomic (suc n) = atomic n

default-or-late : ∀ n → need n 0 ≡ n
default-or-late zero = refl
default-or-late (suc n) = refl

unsecured : ∀ r u → need (r + u) r ≡ u
unsecured zero u = default-or-late u
unsecured (suc r) u = unsecured r u

assoc : ∀ a b c → (a + b) + c ≡ a + (b + c)
assoc zero b c = refl
assoc (suc a) b c rewrite assoc a b c = refl

carry : ∀ a b → a + suc b ≡ suc (a + b)
carry zero b = refl
carry (suc a) b rewrite carry a b = refl

-- Virtual token account dominating actual stakeable credit.
-- Omit holds. Charge one token on each adverse bet. On a priority
-- override grant the full B tokens even if the real bet loses.
module Tokens (B : Nat) where
  data Play : Nat → Nat → Nat → Set where
    stop : ∀ {b} → Play b 0 0
    adverse : ∀ {b k w} → Play b k w → Play (suc b) (suc k) w
    override : ∀ {b k w} → Play (B + b) k w → Play b (suc k) (suc w)

  allowance : Nat → Nat
  allowance zero = 0
  allowance (suc w) = suc (allowance w + B)

  -- k nonzero stakes, w overrides, b initial tokens.
  count : ∀ {b k w} → Play b k w → k ≤ allowance w + b
  count stop = z≤
  count (adverse {b} {k} {w} p) rewrite carry (allowance w) b = ss (count p)
  count (override {b} {k} {w} p) rewrite assoc (allowance w) B b = ss (count p)
