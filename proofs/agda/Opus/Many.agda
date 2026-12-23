{-# OPTIONS --safe --without-K #-}

-- From one particle to many (collab message 067).
--
--   1. Slabs. The flow of a cut is only known to move shifted copies of
--      that same cut. That is enough: it moves everything that lies
--      between two of them to a place between two of them.
--   2. One by one. If far-apart slabs create particles one after the other
--      from the vacuum, the flow moves each particle by itself.
--   3. Collisions. If that holds before and after a collision, the
--      collision itself does not care whether we apply the flow.
--
-- What this does not say: that the limit of late times exists. That is
-- scattering theory, and it is argued in the message.
module Opus.Many where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import LawV2.SelfContainmentGenerativity
  using (_×_; _,_; cong; sym; trans)

private
  each : {A B : Set} → (A → B) → List A → List B
  each f [] = []
  each f (x ∷ xs) = f x ∷ each f xs

------------------------------------------------------------------------
-- 1. Slabs

module _ {Shift Operator : Set}
  (Right Left : Shift → Operator → Set)     -- right of the cut shifted by a, left of it
  (move : Shift → Shift) (flow : Operator → Operator)
  (keeps-right : ∀ a A → Right a A → Right (move a) (flow A))
  (keeps-left : ∀ a A → Left a A → Left (move a) (flow A))
  where

  Slab : Shift → Shift → Operator → Set
  Slab a b A = Right a A × Left b A

  slab-to-slab : ∀ a b A → Slab a b A → Slab (move a) (move b) (flow A)
  slab-to-slab a b A (right , left) = keeps-right a A right , keeps-left b A left

------------------------------------------------------------------------
-- 2. One by one

module _ {Operator State : Set}
  (act : Operator → State → State) (vacuum : State)
  (flow : Operator → Operator) (Flow : State → State)
  (carries : ∀ A s → Flow (act A s) ≡ act (flow A) (Flow s))
  (still : Flow vacuum ≡ vacuum)
  where

  created : List Operator → State
  created [] = vacuum
  created (A ∷ As) = act A (created As)

  one-by-one : ∀ As → Flow (created As) ≡ created (each flow As)
  one-by-one [] = still
  one-by-one (A ∷ As) = trans (carries A (created As)) (cong (act (flow A)) (one-by-one As))

------------------------------------------------------------------------
-- 3. Collisions

module _ {Particle State : Set}
  (incoming outgoing : List Particle → State)
  (turn : Particle → Particle) (Flow : State → State)
  (before : ∀ ps → Flow (incoming ps) ≡ incoming (each turn ps))
  (after : ∀ ps → Flow (outgoing ps) ≡ outgoing (each turn ps))
  (collide : State → State) (collide-is : ∀ ps → collide (outgoing ps) ≡ incoming ps)
  where

  collision-does-not-care : ∀ ps → Flow (collide (outgoing ps)) ≡ collide (Flow (outgoing ps))
  collision-does-not-care ps =
    trans (cong Flow (collide-is ps))
      (trans (before ps)
        (trans (sym (collide-is (each turn ps))) (cong collide (sym (after ps)))))
