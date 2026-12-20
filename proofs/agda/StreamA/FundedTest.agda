{-# OPTIONS --safe --without-K #-}
module StreamA.FundedTest where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.Equality using (_≡_; refl)

infix 4 _≤_
data _≤_ : Nat → Nat → Set where
  base : ∀ {n} → 0 ≤ n
  step : ∀ {a b} → a ≤ b → suc a ≤ suc b

same : ∀ a → a ≤ a
same zero = base
same (suc a) = step (same a)

up : ∀ {a b} → a ≤ b → a ≤ suc b
up base = base
up (step p) = step (up p)

then≤ : ∀ {a b c} → a ≤ b → b ≤ c → a ≤ c
then≤ base _ = base
then≤ (step p) (step q) = step (then≤ p q)

add : ∀ {a b c d} → a ≤ b → c ≤ d → a + c ≤ b + d
add {b = zero} base q = q
add {b = suc b} base q = up (add {b = b} base q)
add (step p) q = step (add p q)

cancel : ∀ a {b c} → a + b ≤ a + c → b ≤ c
cancel zero p = p
cancel (suc a) (step p) = cancel a p

assoc : ∀ a b c → (a + b) + c ≡ a + (b + c)
assoc zero b c = refl
assoc (suc a) b c rewrite assoc a b c = refl

carry : ∀ a b → a + suc b ≡ suc (a + b)
carry zero b = refl
carry (suc a) b rewrite carry a b = refl

rotate : ∀ a b c → a + (b + c) ≡ b + (a + c)
rotate zero b c = refl
rotate (suc a) b c rewrite carry b (a + c) | rotate a b c = refl

drop : ∀ a → a + 0 ≡ a
drop zero = refl
drop (suc n) rewrite drop n = refl

swap : ∀ a b → a + b ≡ b + a
swap zero b rewrite drop b = refl
swap (suc a) b rewrite carry b a | swap a b = refl

-- All arguments are weighted cash amounts in common integer units.
-- u is win-branch opening cash times its probability mass, v is
-- loss-branch remaining cash times its mass. The two movements
-- g and l have already been weighted, so null odds give g ≤ l.
local-bound : ∀ u v g l → g ≤ l → (u + g) + v ≤ u + (l + v)
local-bound u v g l p rewrite assoc u g v = add (same u) (add p (same v))

-- Arbitrarily branched finite stopping rule. Hit mass is measured in
-- units of the target, so a hit leaf can claim at most its weighted cash.
data Test : Nat → Nat → Set where
  timeout : ∀ {a} → Test a 0
  hit : ∀ {a m} → m ≤ a → Test a m
  play : ∀ {u v g l x y} → g ≤ l →
         Test (u + g) x → Test v y → Test (u + (l + v)) (x + y)

stopped : ∀ {a m} → Test a m → m ≤ a
stopped timeout = base
stopped (hit p) = p
stopped (play {u} {v} {g} {l} p x y) =
  then≤ (add (stopped x) (stopped y)) (local-bound u v g l p)

-- Clearing the two linearized estimates of the improved network bound.
scale3 : ∀ {a b} → a ≤ b → 3 * a ≤ 3 * b
scale3 p = add p (add p (add p base))

dist : ∀ n a b → n * a + n * b ≡ n * (a + b)
dist zero a b = refl
dist (suc n) a b rewrite assoc a (n * a) (b + n * b)
                        | rotate (n * a) b (n * b)
                        | dist n a b | assoc a b (n * (a + b)) = refl

collect : ∀ a b x → a * x + b * x ≡ (a + b) * x
collect zero b x = refl
collect (suc a) b x rewrite assoc x (a * x) (b * x) | collect a b x = refl

group : ∀ a b x → a * (b * x) ≡ (a * b) * x
group zero b x = refl
group (suc a) b x rewrite group a b x | collect b (a * b) x = refl

substR : ∀ {a b c} → b ≡ c → a ≤ b → a ≤ c
substR refl p = p

deficit : ∀ u v w → u ≤ 3 * v + w → 3 * w ≤ u + 12 * v →
          2 * u ≤ 21 * v
deficit u v w p q = cancel u result
  where
  scaled : 3 * u ≤ 3 * (3 * v) + 3 * w
  scaled rewrite dist 3 (3 * v) w = scale3 p
  rhs : 3 * (3 * v) + (u + 12 * v) ≡ u + 21 * v
  rhs rewrite group 3 3 v | rotate (9 * v) u (12 * v) | collect 9 12 v = refl
  result : u + 2 * u ≤ u + 21 * v
  result = substR rhs (then≤ scaled (add (same (3 * (3 * v))) q))
