{-# OPTIONS --safe --without-K #-}

-- Scale rational transverse widths to natural numbers. At a vertex of
-- the equal-leg strip model, zero signed angular defect is equivalent
-- to left + right = centre + centre (geometric derivation in the note).
module RecordGeometry.WarpedPorts where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.Equality using (_≡_; refl)

data Empty : Set where

infix 4 _≤_
data _≤_ : Nat → Nat → Set where
  base : ∀ {n} → zero ≤ n
  step : ∀ {a b} → a ≤ b → suc a ≤ suc b

private
  variable a b c d : Nat

  sym : a ≡ b → b ≡ a
  sym refl = refl

  trans : a ≡ b → b ≡ c → a ≡ c
  trans refl p = p

  inj : suc a ≡ suc b → a ≡ b
  inj refl = refl

  unique : a ≤ b → b ≤ a → a ≡ b
  unique base base = refl
  unique (step p) (step q) with unique p q
  ... | refl = refl

  -- From a + b = c + d and a ≤ c infer d ≤ b.
  other : a ≤ c → a + b ≡ c + d → d ≤ b
  other {c = c} {d = d} base refl = tail c d
    where
    weaken : ∀ {i j} → i ≤ j → i ≤ suc j
    weaken base = base
    weaken (step p) = step (weaken p)

    tail : ∀ i j → j ≤ i + j
    tail zero zero = base
    tail zero (suc j) = step (tail zero j)
    tail (suc i) j = weaken (tail i j)
  other (step p) h = other p (inj h)

Flat : Nat → Nat → Nat → Set
Flat l m r = l + r ≡ m + m

-- At a maximum a zero defect forces the forward neighbour to tie.
plateau : a ≤ b → c ≤ b → Flat a b c → c ≡ b
plateau p q h = unique q (other p h)

-- Unroll a cyclic sequence starting from a maximum at position one.
-- The theorem needs only the global upper bound, even for an infinite ray.
module Strip (f : Nat → Nat)
             (bound : ∀ n → f n ≤ f 1)
             (flat : ∀ n → Flat (f n) (f (suc n)) (f (suc (suc n)))) where

  next : ∀ n → f (suc n) ≡ f 1 → f (suc (suc n)) ≡ f 1
  next n p = plateau (bound n) (bound (suc (suc n)))
                      (trans (flat n) (twice p))
    where
    twice : ∀ {x y : Nat} → x ≡ y → x + x ≡ y + y
    twice refl = refl

  constant : ∀ n → f (suc n) ≡ f 1
  constant zero = refl
  constant (suc n) = next n (constant n)

  no-drop : ∀ n → (f 1 ≡ f (suc n) → Empty) → Empty
  no-drop n different = different (sym (constant n))

-- A single strict drop next to a maximum already certifies a defect.
bump : Flat 2 3 2 → Empty
bump ()
