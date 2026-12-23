{-# OPTIONS --safe --without-K #-}

-- The mirror of a cut (collab message 061).
--
--   1. The region and the vacuum fix the mirror. So it commutes with every
--      symmetry that leaves both alone, a charge rotation for example.
--   2. The mirror turns phases round. So for every state of definite energy
--      and charge there is one with the same energy and the opposite charge.
--      If the charge is not its own opposite, this is another state:
--      antimatter exists.
--   3. A full turn is made of two mirrors. If things on opposite sides of a
--      cut pass each other with a twist, a full turn is that twist, applied
--      twice. This is the link between spin and statistics.
--
-- What this does not say: that a cut in nature has such a mirror. That comes
-- from theorems about quantum fields which are quoted in the message.
module Opus.Mirror where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import LawV2.SelfContainmentGenerativity
  using (¬_; _×_; _,_; cong; sym; trans)

------------------------------------------------------------------------
-- 1. Symmetries commute with the mirror

module _ {State : Set}
  (Is-mirror : (State → State) → Set)
  (only-one : ∀ {j k} → Is-mirror j → Is-mirror k → ∀ x → j x ≡ k x)
  where

  symmetry-commutes : ∀ {mirror} (go back : State → State) → (∀ x → back (go x) ≡ x) →
    Is-mirror mirror → Is-mirror (λ x → go (mirror (back x))) →
    ∀ x → mirror (go x) ≡ go (mirror x)
  symmetry-commutes {mirror} go back undo m carried x =
    trans (only-one m carried (go x)) (cong (λ y → go (mirror y)) (undo x))

------------------------------------------------------------------------
-- 2. Antimatter

module _ {State Phase Time Angle : Set}
  (_·_ : Phase → State → State) (opposite : Phase → Phase)
  (twice : ∀ p → opposite (opposite p) ≡ p)
  (evolve : Time → State → State) (back : Time → Time)
  (rotate : Angle → State → State)
  (mirror : State → State)
  (turns-phases : ∀ p x → mirror (p · x) ≡ (opposite p · mirror x))
  (turns-time : ∀ t x → mirror (evolve (back t) x) ≡ evolve t (mirror x))
  (keeps-rotation : ∀ a x → mirror (rotate a x) ≡ rotate a (mirror x))
  where

  Has-energy : (Time → Phase) → State → Set
  Has-energy e x = ∀ t → evolve t x ≡ (e t · x)

  Has-charge : (Angle → Phase) → State → Set
  Has-charge q x = ∀ a → rotate a x ≡ (q a · x)

  same-energy : ∀ {e x} → (∀ t → e (back t) ≡ opposite (e t)) →
    Has-energy e x → Has-energy e (mirror x)
  same-energy {e} {x} odd at t =
    trans (sym (turns-time t x))
      (trans (cong mirror (at (back t)))
        (trans (turns-phases (e (back t)) x)
          (cong (_· mirror x) (trans (cong opposite (odd t)) (twice (e t))))))

  opposite-charge : ∀ {q x} → Has-charge q x → Has-charge (λ a → opposite (q a)) (mirror x)
  opposite-charge {q} {x} at a =
    trans (sym (keeps-rotation a x)) (trans (cong mirror (at a)) (turns-phases (q a) x))

  antimatter-exists : ∀ {q x} → Has-charge q x →
    (Σ Angle λ a → ¬ ((q a · x) ≡ (opposite (q a) · x))) → ¬ (mirror x ≡ x)
  antimatter-exists {q} {x} at (a , differs) same =
    differs (trans (sym (at a)) (trans (cong (rotate a) (sym same))
      (trans (opposite-charge at a) (cong (opposite (q a) ·_) same))))

------------------------------------------------------------------------
-- 3. A full turn is the twist, applied twice

module _ {Move : Set}
  (_∘_ : Move → Move → Move)
  (group : ∀ a b c → (a ∘ b) ∘ c ≡ a ∘ (b ∘ c))
  where

  -- here, there: mirrors of a cut and of the same cut turned by half a turn.
  spin-and-statistics : ∀ here there full twist untwist →
    (there ∘ here) ≡ full →                    -- two mirrors make a turn
    there ≡ (twist ∘ here) ∘ untwist →         -- the other side, up to a twist
    (here ∘ untwist) ∘ here ≡ twist →          -- the mirror turns phases round
    full ≡ twist ∘ twist
  spin-and-statistics here there full twist untwist turn other round =
    trans (sym turn)
      (trans (cong (_∘ here) other)
        (trans (group (twist ∘ here) untwist here)
          (trans (group twist here (untwist ∘ here))
            (cong (twist ∘_) (trans (sym (group here untwist here)) round)))))
