{-# OPTIONS --safe --without-K #-}

-- Sprint 6, turn 7. A wave that comes out of an old hole is paired with the radiation outside.
-- Then what one meets behind the edge is not its partner. The algebra of it.
--
--   same-road          two ways of asking the wave agree, if it answers like A in one question and like E in the other
--   cannot-pair-twice  ... but the two questions of a wave go against each other. So this cannot be, if A and E are two things
module Opus.S6_OldHole where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Opus.S2_AreaLaw using (sym; trans; cong)
open import Opus.S2_MustAnswer using (⊥)

-- A state, and questions that act on it. Z-wave and X-wave are the two questions of the wave.
-- Z-inside is asked behind the edge, X-far is asked of the radiation far away.
module _ {State : Set} (state : State) (other-sign : State → State)
         (Z-wave X-wave Z-inside X-far : State → State)
         -- different things: the order in which they are asked does not matter
         (inside-and-wave : ∀ s → Z-inside (X-wave s) ≡ X-wave (Z-inside s))
         (far-and-wave    : ∀ s → Z-wave (X-far s) ≡ X-far (Z-wave s))
         (inside-and-far  : ∀ s → Z-inside (X-far s) ≡ X-far (Z-inside s))
         -- the wave answers like the inside in one question, and like the radiation in the other
         (like-inside : Z-wave state ≡ Z-inside state)
         (like-far    : X-wave state ≡ X-far state) where

  same-road : Z-wave (X-wave state) ≡ X-wave (Z-wave state)
  same-road = trans (trans (cong Z-wave like-far) (trans (far-and-wave state) (cong X-far like-inside)))
                    (sym (trans (cong X-wave like-inside) (trans (sym (inside-and-wave state))
                         (trans (cong Z-inside like-far) (inside-and-far state)))))

  cannot-pair-twice : (∀ s → Z-wave (X-wave s) ≡ other-sign (X-wave (Z-wave s))) →
                      (X-wave (Z-wave state) ≡ other-sign (X-wave (Z-wave state)) → ⊥) → ⊥
  cannot-pair-twice against not-nothing = not-nothing (trans (sym same-road) (against state))
