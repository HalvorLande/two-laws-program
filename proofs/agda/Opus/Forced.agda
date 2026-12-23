{-# OPTIONS --safe --without-K #-}

-- How much of the second law is in the rule for the full entropy
-- (collab message 073).
--
--   1. The two sides of a cut need not have the same full entropy: a ball in
--      empty space has its area, its outside has zero.
--   2. The full entropy never exceeds the value at the edge. If both answer
--      small opposite changes oppositely, they answer in the same way.
--   3. So no small change may make the value dip in every direction, and
--      neither may its opposite.
--   4. A value that stays the same from step to step outward, and is zero far
--      away, is zero at the cut.
--   5. The rule does not give the second law for wavy cuts: a wavy cut may
--      cost more than the flat one beyond it.
--
-- Not proved here: that 3 makes the two slopes of the value proportional
-- (linear algebra), and so leads to 4. That is argued in the message.
module Opus.Forced where

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
open import LawV2.SelfContainmentGenerativity
  using (¬_; _×_; _,_; sym; trans; subst; _≤_; s≤s)

------------------------------------------------------------------------
-- 1. The outside of a ball knows the inside

data Cuts : Set where
  only : Nat → Cuts
  _or_ : Nat → Cuts → Cuts

smaller : Nat → Nat → Nat
smaller zero _ = zero
smaller (suc _) zero = zero
smaller (suc a) (suc b) = suc (smaller a b)

smallest : Cuts → Nat
smallest (only a) = a
smallest (a or rest) = smaller a (smallest rest)

-- cuts that enclose the ball: its edge, and larger spheres
ball : Cuts
ball = 1 or only 4

-- cuts that enclose the outside: the edge, and no cut at all
outside : Cuts
outside = 1 or only 0

sides-differ : ¬ (smallest ball ≡ smallest outside)
sides-differ ()

------------------------------------------------------------------------
-- 2. and 3. Opposite changes, opposite answers

module _ {Change Size : Set} (_⊑_ : Size → Size → Set)
  (antisym : ∀ {a b} → a ⊑ b → b ⊑ a → a ≡ b)
  (opposite : Change → Change) (minus : Size → Size)
  (turns : ∀ {a b} → minus a ⊑ minus b → b ⊑ a)
  (full edge : Change → Size)
  (full-turns : ∀ d → full (opposite d) ≡ minus (full d))
  (edge-turns : ∀ d → edge (opposite d) ≡ minus (edge d))
  (never-above-edge : ∀ d → full d ⊑ edge d)
  where

  nothing-hidden : ∀ d → full d ≡ edge d
  nothing-hidden d =
    antisym (never-above-edge d)
      (turns (subst (_⊑ minus (edge d)) (full-turns d) (subst (full (opposite d) ⊑_) (edge-turns d) (never-above-edge (opposite d)))))

  never-dips : (Dips : Change → Set) → (∀ d → Dips d → ¬ (full d ≡ edge d)) → ∀ d → ¬ Dips d × ¬ Dips (opposite d)
  never-dips Dips dips d = (λ down → dips d down (nothing-hidden d)) , (λ up → dips (opposite d) up (nothing-hidden (opposite d)))

------------------------------------------------------------------------
-- 4. Zero far away, zero here

module _ {Size : Set} (value : Nat → Size) (same : ∀ n → value n ≡ value (suc n)) where

  far-away : ∀ n → value 0 ≡ value n
  far-away zero = refl
  far-away (suc n) = trans (far-away n) (same n)

  zero-here : ∀ {none} n → value n ≡ none → value 0 ≡ none
  zero-here n gone = trans (far-away n) gone

------------------------------------------------------------------------
-- 5. Matter slower than light, empty space

data Cut : Set where
  flat-behind wavy flat-beyond : Cut

cost : Cut → Nat
cost flat-behind = 1
cost wavy = 2
cost flat-beyond = 1

-- full entropy of the wavy side: the edge, or the flat cut that encloses it
full-wavy : smallest (cost wavy or only (cost flat-behind)) ≡ cost flat-behind
full-wavy = refl

second-law-fails-for-wavy-cuts : ¬ (cost wavy ≤ cost flat-beyond)
second-law-fails-for-wavy-cuts (s≤s ())
