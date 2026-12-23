{-# OPTIONS --safe --without-K #-}

-- Regions move as they should, if small pieces do (collab message 075).
--
-- A measurement belongs to a region if, for every fineness, it can be put
-- together from measurements in small pieces around points of the region.
-- A flow takes the pieces at a point to the point where the flow takes it, at
-- the price of some fineness. Any fineness can still be reached.
-- Then the flow takes the region, whatever its shape, to the region where the
-- flow takes its points.
--
-- Assumed as input: the pieces, how they are put together, and what a boost
-- does to one small piece. That is physics and argued in the message.
module Opus.Pieces where

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
open import LawV2.SelfContainmentGenerativity
  using (¬_; _×_; _,_; sym; subst)

module _ {Point Measurement : Set}
  -- Near n y a : the measurement a fits in the piece of fineness n around y
  (Near : Nat → Point → Measurement → Set)
  (_·_ : Measurement → Measurement → Measurement)
  where

  data Built (n : Nat) (region : Point → Set) : Measurement → Set where
    piece : ∀ {y a} → region y → Near n y a → Built n region a
    joined : ∀ {a b} → Built n region a → Built n region b → Built n region (a · b)

  Belongs : (Point → Set) → Measurement → Set
  Belongs region a = ∀ n → Built n region a

  module _ (flow : Point → Point) (act : Measurement → Measurement)
    (act-joins : ∀ a b → act (a · b) ≡ act a · act b)
    -- to end up with fineness n it is enough to start with fineness finer n
    (finer : Nat → Nat)
    (near-stays-near : ∀ n y a → Near (finer n) y a → Near n (flow y) (act a))
    where

    data Moved (region : Point → Set) : Point → Set where
      moved : ∀ {y} → region y → Moved region (flow y)

    built-moves : ∀ {n region a} → Built (finer n) region a → Built n (Moved region) (act a)
    built-moves (piece here fits) = piece (moved here) (near-stays-near _ _ _ fits)
    built-moves {n} {region} (joined {a} {b} left right) =
      subst (Built n (Moved region)) (sym (act-joins a b)) (joined (built-moves left) (built-moves right))

    regions-move : ∀ region a → Belongs region a → Belongs (Moved region) (act a)
    regions-move region a belongs n = built-moves (belongs (finer n))

------------------------------------------------------------------------
-- Flat cuts alone do not suffice: a mixing sideways keeps the height over
-- every flat cut, but takes a point elsewhere.

data Side : Set where
  left right : Side

swap : Side → Side
swap left = right
swap right = left

height : Nat × Side → Nat
height (h , _) = h

mixing : Nat × Side → Nat × Side
mixing (h , s) = h , swap s

flat-cuts-see-nothing : ∀ p → height (mixing p) ≡ height p
flat-cuts-see-nothing (h , s) = refl

yet-it-moves : ¬ (mixing (0 , left) ≡ (0 , left))
yet-it-moves ()
