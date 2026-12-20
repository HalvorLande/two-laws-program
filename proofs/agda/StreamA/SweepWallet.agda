{-# OPTIONS --safe --without-K #-}
module StreamA.SweepWallet where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)

infix 4 _≤_
data _≤_ : Nat → Nat → Set where
  z≤ : ∀ {n} → 0 ≤ n
  ss : ∀ {a b} → a ≤ b → suc a ≤ suc b

same : ∀ n → n ≤ n
same zero = z≤
same (suc n) = ss (same n)

up : ∀ n → n ≤ suc n
up zero = z≤
up (suc n) = ss (up n)

chain : ∀ {a b c} → a ≤ b → b ≤ c → a ≤ c
chain z≤ p = z≤
chain (ss p) (ss q) = ss (chain p q)

pad : ∀ n {a b} → a ≤ b → n + a ≤ n + b
pad zero p = p
pad (suc n) p = ss (pad n p)

assoc : ∀ a b c → (a + b) + c ≡ a + (b + c)
assoc zero b c = refl
assoc (suc a) b c rewrite assoc a b c = refl

carry : ∀ a b → a + suc b ≡ suc (a + b)
carry zero b = refl
carry (suc a) b rewrite carry a b = refl

-- All amounts measured in current grid ticks.  k is the affordable
-- floor stake, w the shadow balance, r the reserve after this round.
-- The upward shadow on a win receives at most one extra tick.
bonus : Bool → Nat → Nat
bonus false n = n
bonus true n = suc n

win-cover : ∀ w k r flag → bonus flag (w + k) + r ≤ (w + k) + suc r
win-cover w k r false rewrite carry (w + k) r = up _
win-cover w k r true rewrite carry (w + k) r = same _

-- On loss gross shadow = w - k.  Write w = k + suc b so the
-- remaining shadow is positive.  The unused tick stays in cash.
loss-cover : ∀ k b r → k + (suc b + r) ≤ (k + suc b) + suc r
loss-cover k b r rewrite assoc k (suc b) (suc r) | carry (suc b) r =
  pad k (up _)

loss-live : ∀ b → 1 ≤ suc b
loss-live b = ss z≤

-- Clipping an upward gross to a cap, with the excess withdrawn.
keep draw : Nat → Nat → Nat
keep zero x = 0
keep (suc c) zero = 0
keep (suc c) (suc x) = suc (keep c x)
draw zero x = x
draw (suc c) zero = 0
draw (suc c) (suc x) = draw c x

split : ∀ c x → keep c x + draw c x ≡ x
split zero x = refl
split (suc c) zero = refl
split (suc c) (suc x) rewrite split c x = refl

keep-order : ∀ c {x y} → x ≤ y → keep c x ≤ keep c y
keep-order zero p = z≤
keep-order (suc c) z≤ = z≤
keep-order (suc c) (ss p) = ss (keep-order c p)

draw-order : ∀ c {x y} → x ≤ y → draw c x ≤ draw c y
draw-order zero p = p
draw-order (suc c) z≤ = z≤
draw-order (suc c) (ss p) = draw-order c p

-- One finite stage of the negative construction, measured in a
-- common subunit. An exception costs at least the charged amount.
data Stage : Nat → Nat → Nat → Set where
  stop : ∀ {u} → Stage u 0 u
  step : ∀ {u h v total end} → h + v ≤ u → Stage v total end →
         Stage u (h + total) end

charged : ∀ {u total end} → Stage u total end → total + end ≤ u
charged stop = same _
charged (step {h = h} {total = t} {end = e} p s) rewrite assoc h t e =
  chain (pad h (charged s)) p
