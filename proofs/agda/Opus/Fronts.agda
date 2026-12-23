{-# OPTIONS --safe --without-K #-}

-- Steps 10 and 11, line by line: from the front of one passing body to all
-- flat sides and all regions (collab message 083).
--
-- A flat side is named by its two light directions. A body that flies along
-- the direction k shows directly what its tilt does to flat sides that have k
-- as one of their two directions. It shows nothing directly about the others,
-- because the seam cuts them in two.
--
--   1. The others follow. Reach the side by a tilt along its own front, and
--      let the body move that tilt along.
--   2. The same for any sequence of bodies.
--   3. What can be measured in a region is what belongs to every flat side
--      around it. So regions move as they should too.
--
-- Assumed as input: what a body does on its own front (V1 and duality), and
-- that moves can be composed and undone. That is physics and argued in the
-- message.
module Opus.Fronts where

open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import LawV2.SelfContainmentGenerativity
  using (_×_; _,_; _⊎_; inl; inr; cong; sym; trans; subst)

module _ {Ray Motion Side : Set}
  -- motions act on light rays and on flat sides, and can be composed and undone
  (_then_ : Motion → Motion → Motion) (undo : Motion → Motion)
  (turn : Motion → Ray → Ray)
  (turn-then : ∀ g h k → turn (g then h) k ≡ turn h (turn g k))
  (turn-undo : ∀ g k → turn (undo g) (turn g k) ≡ k)
  (side : Ray → Ray → Side)
  (move : Motion → Side → Side)
  (move-then : ∀ g h s → move (g then h) s ≡ move h (move g s))
  (move-undo : ∀ g s → move (undo g) (move g s) ≡ s)
  -- Along k g : the motion g is the tilt behind a body that flies along k
  (Along : Ray → Motion → Set)
  (keeps-its-ray : ∀ {k g} → Along k g → turn g k ≡ k)
  -- line 5: what the body shows directly
  (first-front : ∀ {k g} l → Along k g → move g (side k l) ≡ side k (turn g l))
  (second-front : ∀ {k g} l → Along k g → move g (side l k) ≡ side (turn g l) k)
  -- a tilt, moved along by another motion, is a tilt along the moved ray
  (moved-along : ∀ {k g} h → Along k g → Along (turn h k) (undo h then (g then h)))
  -- two rays are the same or apart, and tilts along l connect all rays apart from l
  (Apart : Ray → Ray → Set)
  (same-or-apart : ∀ k l → (k ≡ l) ⊎ Apart k l)
  (reach : ∀ l k m → Apart k l → Apart m l → Σ Motion λ g → Along l g × (turn g k ≡ m))
  where

  ----------------------------------------------------------------------
  -- 1. One body, every flat side

  private
    undone : ∀ {k h} → Along k h → turn (undo h) k ≡ k
    undone {k} {h} along = trans (cong (turn (undo h)) (sym (keeps-its-ray along))) (turn-undo h k)

    carried : ∀ h g s → move h (move g s) ≡ move (undo h then (g then h)) (move h s)
    carried h g s = sym (trans (move-then (undo h) (g then h) (move h s))
      (trans (cong (move (g then h)) (move-undo h s)) (move-then g h s)))

  every-side : ∀ {k h} l m → Along k h → Apart m l → move h (side l m) ≡ side (turn h l) (turn h m)
  every-side {k} {h} l m along apart with same-or-apart k l
  ... | inl refl = trans (first-front m along) (cong (λ r → side r (turn h m)) (sym (keeps-its-ray along)))
  ... | inr k-apart with reach l k m k-apart apart
  ...   | g , along-l , refl =
    trans (cong (move h) (sym (first-front k along-l)))
      (trans (carried h g (side l k))
        (trans (cong (move (undo h then (g then h))) (second-front l along))
          (trans (first-front k (moved-along h along-l)) (cong (side (turn h l)) there))))
    where
    there : turn (undo h then (g then h)) k ≡ turn h (turn g k)
    there = trans (turn-then (undo h) (g then h) k)
      (trans (cong (turn (g then h)) (undone along)) (turn-then g h k))

  ----------------------------------------------------------------------
  -- 2. Many bodies, one after the other

  data Bodies : Motion → Set where
    one : ∀ {k h} → Along k h → Bodies h
    more : ∀ {g h} → Bodies g → Bodies h → Bodies (g then h)

  module _ (apart-stays : ∀ {g k l} → Bodies g → Apart k l → Apart (turn g k) (turn g l)) where

    every-motion : ∀ {g} l m → Bodies g → Apart m l → move g (side l m) ≡ side (turn g l) (turn g m)
    every-motion l m (one along) apart = every-side l m along apart
    every-motion l m (more {g} {h} first later) apart =
      trans (move-then g h (side l m))
        (trans (cong (move h) (every-motion l m first apart))
          (trans (every-motion (turn g l) (turn g m) later (apart-stays first apart))
            (trans (cong (λ r → side r (turn h (turn g m))) (sym (turn-then g h l)))
              (cong (side (turn (g then h) l)) (sym (turn-then g h m))))))

------------------------------------------------------------------------
-- 3. Regions

module _ {Point Measurement Side : Set}
  (_∈_ : Measurement → Side → Set) (_lies-in_ : Point → Side → Set)
  (go : Point → Point) (act : Measurement → Measurement) (there here : Side → Side)
  (there-here : ∀ s → there (here s) ≡ s)
  (points : ∀ p s → go p lies-in s → p lies-in here s)
  (measurements : ∀ a s → a ∈ s → act a ∈ there s)
  where

  Within : (Point → Set) → Measurement → Set
  Within region a = ∀ s → (∀ p → region p → p lies-in s) → a ∈ s

  data Moved (region : Point → Set) : Point → Set where
    moved : ∀ {p} → region p → Moved region (go p)

  regions-too : ∀ region a → Within region a → Within (Moved region) (act a)
  regions-too region a within s around =
    subst (act a ∈_) (there-here s)
      (measurements a (here s) (within (here s) (λ p inside → points p s (around (go p) (moved inside)))))
