{-# OPTIONS --safe --without-K #-}

-- A passing body tilts the world, so the tilt is a symmetry (collab message 079).
--
--   1. What disturbs nobody beyond the tilted side belongs to the tilted side.
--      Input: signals cross the seam along the light cone (V1), and what
--      disturbs nobody on one side belongs to the other (duality).
--   2. Every sequence of tilts is a symmetry too, and it keeps the vacuum.
--   3. The vacuum stays: it is the only state in which a kept quantity is zero.
--   4. One renaming of directions cannot undo two different tilts. So the tilt
--      is not a matter of names.
--   5. Tilts in two opposite directions make half a turn.
--
-- Assumed as input: what one passing body does. That is physics and argued in
-- the message.
module Opus.Tilt where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.Int using (Int; pos; negsuc)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import LawV2.SelfContainmentGenerativity
  using (¬_; _×_; _,_; cong; sym; trans)

------------------------------------------------------------------------
-- 1 and 2. Sides, tilts and the vacuum

module _ {Side Tilt State Measurement : Set}
  (tilted : Tilt → Side → Side)
  (opposite : Side → Side)
  (_∈_ : Measurement → Side → Set)
  (_undisturbed-by_ : Measurement → Measurement → Set)
  (move : Tilt → Measurement → Measurement)
  (pass : Tilt → State → State) (vacuum : State)
  (duality : ∀ {a side} → (∀ b → b ∈ opposite side → b undisturbed-by a) → a ∈ side)
  (along-the-light-cone : ∀ {a side} t → a ∈ side →
    ∀ b → b ∈ opposite (tilted t side) → b undisturbed-by move t a)
  (vacuum-stays : ∀ t → pass t vacuum ≡ vacuum)
  where

  one-tilt : ∀ {a side} t → a ∈ side → move t a ∈ tilted t side
  one-tilt t here = duality (along-the-light-cone t here)

  all-tilted : List Tilt → Side → Side
  all-tilted [] side = side
  all-tilted (t ∷ ts) side = tilted t (all-tilted ts side)

  all-moved : List Tilt → Measurement → Measurement
  all-moved [] a = a
  all-moved (t ∷ ts) a = move t (all-moved ts a)

  all-passed : List Tilt → State → State
  all-passed [] s = s
  all-passed (t ∷ ts) s = pass t (all-passed ts s)

  every-sequence : ∀ {a side} ts → a ∈ side →
    (all-moved ts a ∈ all-tilted ts side) × (all-passed ts vacuum ≡ vacuum)
  every-sequence [] here = here , refl
  every-sequence (t ∷ ts) here with every-sequence ts here
  ... | there , same = one-tilt t there , trans (cong (pass t) same) (vacuum-stays t)

------------------------------------------------------------------------
-- 3. Why the vacuum stays
--
-- Note (turns 83 to 85). The last hypothesis below, that only the vacuum has
-- nothing left, holds behind a heavy body in its ground state. It fails for a
-- flash of light, because more light may run along with it. The proof of step
-- 10 no longer needs it. Likewise `along-the-light-cone` above is meant only
-- for sides on the front of the body, see Fronts.agda.

only-the-vacuum : {State : Set} (kept : State → Nat) (pass : State → State) (vacuum : State) →
  (∀ s → kept (pass s) ≡ kept s) → kept vacuum ≡ 0 → (∀ s → kept s ≡ 0 → s ≡ vacuum) →
  pass vacuum ≡ vacuum
only-the-vacuum kept pass vacuum same none only = only (pass vacuum) (trans (same vacuum) none)

------------------------------------------------------------------------
-- 4. Not a matter of names

no-renaming : {Direction : Set} (here there : Direction → Direction) (p q : Direction) →
  here p ≡ there q → ¬ (p ≡ q) →
  ¬ (Σ (Direction → Direction) λ rename → (∀ d → rename (here d) ≡ d) × (∀ d → rename (there d) ≡ d))
no-renaming here there p q meet differ (rename , undoes-here , undoes-there) =
  differ (trans (sym (undoes-here p)) (trans (cong rename meet) (undoes-there q)))

------------------------------------------------------------------------
-- 5. Two opposite directions of flight

private
  _⊖_ : Nat → Nat → Int
  m ⊖ zero = pos m
  zero ⊖ suc n = negsuc n
  suc m ⊖ suc n = m ⊖ n

  _⊕_ : Int → Int → Int
  pos m ⊕ pos n = pos (m + n)
  pos m ⊕ negsuc n = m ⊖ suc n
  negsuc m ⊕ pos n = n ⊖ suc m
  negsuc m ⊕ negsuc n = negsuc (suc (m + n))

  minus : Nat → Int
  minus zero = pos 0
  minus (suc n) = negsuc n

  _⊗_ : Int → Int → Int
  pos m ⊗ pos n = pos (m * n)
  pos m ⊗ negsuc n = minus (m * suc n)
  negsuc m ⊗ pos n = minus (suc m * n)
  negsuc m ⊗ negsuc n = pos (suc m * suc n)

record Matrix : Set where
  constructor [_,_/_,_]
  field a b c d : Int

_∙_ : Matrix → Matrix → Matrix
[ a , b / c , d ] ∙ [ e , f / g , h ] =
  [ (a ⊗ e) ⊕ (b ⊗ g) , (a ⊗ f) ⊕ (b ⊗ h) / (c ⊗ e) ⊕ (d ⊗ g) , (c ⊗ f) ⊕ (d ⊗ h) ]

-- The usual two-by-two form of tilts, as they act on spin one half.
forth back half-turn : Matrix
forth = [ pos 1 , pos 1 / pos 0 , pos 1 ]
back = [ pos 1 , pos 0 / negsuc 0 , pos 1 ]
half-turn = [ pos 0 , pos 1 / negsuc 0 , pos 0 ]

tilts-make-half-a-turn : forth ∙ (back ∙ forth) ≡ half-turn
tilts-make-half-a-turn = refl

-- Two half turns are a full turn, and that is minus one for spin one half.
full-turn : half-turn ∙ half-turn ≡ [ negsuc 0 , pos 0 / pos 0 , negsuc 0 ]
full-turn = refl
