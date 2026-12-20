{-# OPTIONS --safe --without-K #-}
module StreamA.NetworkDeficit where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.Equality using (_≡_; refl)

-- Clear denominators after the analytic estimates.
-- u = unit, v = scaled deficit, w = scaled absolute triple moment.
-- The second premise follows from r² ≤ 12d and (4r - 3)² ≥ 0.
infix 4 _≤_
data _≤_ : Nat → Nat → Set where
  base : ∀ {b} → zero ≤ b
  step : ∀ {a b} → a ≤ b → suc a ≤ suc b

id≤ : ∀ a → a ≤ a
id≤ zero = base
id≤ (suc a) = step (id≤ a)

weaken : ∀ {a b} → a ≤ b → a ≤ suc b
weaken base = base
weaken (step h) = step (weaken h)

chain : ∀ {a b c} → a ≤ b → b ≤ c → a ≤ c
chain base q = base
chain (step p) (step q) = step (chain p q)

add : ∀ {a b c d} → a ≤ b → c ≤ d → a + c ≤ b + d
add {b = zero} base q = q
add {b = suc b} base q = weaken (add {b = b} base q)
add (step p) q = step (add p q)

cancel : ∀ x {a b} → x + a ≤ x + b → a ≤ b
cancel zero h = h
cancel (suc x) (step h) = cancel x h

assoc : ∀ a b c → (a + b) + c ≡ a + (b + c)
assoc zero b c = refl
assoc (suc a) b c rewrite assoc a b c = refl

carry : ∀ a b → a + suc b ≡ suc (a + b)
carry zero b = refl
carry (suc a) b rewrite carry a b = refl

drop : ∀ a → a + zero ≡ a
drop zero = refl
drop (suc a) rewrite drop a = refl

comm : ∀ a b → a + b ≡ b + a
comm zero b rewrite drop b = refl
comm (suc a) b rewrite carry b a | comm a b = refl

rotate : ∀ a b c → a + (b + c) ≡ b + (a + c)
rotate zero b c = refl
rotate (suc a) b c rewrite carry b (a + c) | rotate a b c = refl

distrib : ∀ n a b → (n * a) + (n * b) ≡ n * (a + b)
distrib zero a b = refl
distrib (suc n) a b
  rewrite assoc a (n * a) (b + n * b)
        | rotate (n * a) b (n * b)
        | distrib n a b | assoc a b (n * (a + b)) = refl

scale : ∀ n {a b} → a ≤ b → n * a ≤ n * b
scale zero p = base
scale (suc n) p = add p (scale n p)

collect : ∀ a b x → a * x + b * x ≡ (a + b) * x
collect zero b x = refl
collect (suc a) b x rewrite assoc x (a * x) (b * x) | collect a b x = refl

group : ∀ a b x → a * (b * x) ≡ (a * b) * x
group zero b x = refl
group (suc a) b x rewrite group a b x | collect b (a * b) x = refl

-- k·u ≤ k·(6v + w), and 8w ≤ 3u + 64v, so 5u ≤ 112v.
deficit : ∀ u v w → u ≤ 6 * v + w → 8 * w ≤ 3 * u + 64 * v →
          5 * u ≤ 112 * v
deficit u v w first tangent = cancel (3 * u) result
  where
  lhs : 3 * u + 5 * u ≡ 8 * u
  lhs = collect 3 5 u

  rhs : 8 * (6 * v) + (3 * u + 64 * v) ≡ 3 * u + 112 * v
  rhs rewrite group 8 6 v | rotate (48 * v) (3 * u) (64 * v)
              | collect 48 64 v = refl

  scaled : 8 * u ≤ 8 * (6 * v) + 8 * w
  scaled rewrite distrib 8 (6 * v) w = scale 8 first

  result : 3 * u + 5 * u ≤ 3 * u + 112 * v
  result rewrite lhs = substR rhs (chain scaled (add (id≤ (8 * (6 * v))) tangent))
    where
    substR : ∀ {a b c} → b ≡ c → a ≤ b → a ≤ c
    substR refl p = p

-- Independent classical source strings of opposite parity can fit
-- the three matched-axis tests. Only one response is read per endpoint.
data Sign : Set where
  pos neg : Sign

flip : Sign → Sign
flip pos = neg
flip neg = pos

infixl 6 _⊙_
_⊙_ : Sign → Sign → Sign
pos ⊙ y = y
neg ⊙ y = flip y

odd-report : ∀ a b c d →
  ((a ⊙ c) ⊙ (b ⊙ d)) ⊙ ((a ⊙ b) ⊙ flip (c ⊙ d)) ≡ neg
odd-report pos pos pos pos = refl
odd-report pos pos pos neg = refl
odd-report pos pos neg pos = refl
odd-report pos pos neg neg = refl
odd-report pos neg pos pos = refl
odd-report pos neg pos neg = refl
odd-report pos neg neg pos = refl
odd-report pos neg neg neg = refl
odd-report neg pos pos pos = refl
odd-report neg pos pos neg = refl
odd-report neg pos neg pos = refl
odd-report neg pos neg neg = refl
odd-report neg neg pos pos = refl
odd-report neg neg pos neg = refl
odd-report neg neg neg pos = refl
odd-report neg neg neg neg = refl
