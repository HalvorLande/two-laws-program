{-# OPTIONS --safe --without-K #-}

-- Three repairs found while writing out the whole chain (collab message 065).
--
--   1. Shared flows. If the one-sided flows of four regions fit together
--      (exact strong subadditivity), then so do the two-sided ones. This is
--      what tilted cuts need. The light rays need not be independent.
--   2. If every piece of a front commutes with the shift of the whole
--      front, the energy through a piece grows in even steps.
--   3. The entropy of a side never exceeds the value at its own edge, so
--      "the largest over all snapshots" exists. And if a side can be
--      enclosed by no cut at all, its full entropy is zero.
--
-- What this does not say: that quantum regions satisfy the assumptions.
-- That is argued in the message.
module Opus.Chain where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero)
open import LawV2.SelfContainmentGenerativity
  using (cong; sym; trans; subst; _≤_; z≤n)

------------------------------------------------------------------------
-- 1. Shared flows

module _ {Flow : Set} (_∘_ : Flow → Flow → Flow) (still : Flow)
  (group : ∀ a b c → (a ∘ b) ∘ c ≡ a ∘ (b ∘ c))
  (still-right : ∀ a → a ∘ still ≡ a) (still-left : ∀ a → still ∘ a ≡ a)
  where

  -- Four nested regions: small ⊂ left, right ⊂ all. near: flows of these
  -- regions. V: what `right` adds to `small`, W: the same on the far side.
  two-sided : ∀ small left right all V W back-small back-right →
    all ≡ left ∘ V → right ≡ small ∘ V → V ∘ W ≡ W ∘ V →
    back-small ∘ small ≡ still → right ∘ back-right ≡ still →
    (all ∘ W) ∘ back-right ≡ (left ∘ W) ∘ back-small
  two-sided small left right all V W back-small back-right all-is right-is commute undo-small undo-right =
    trans (cong (_∘ back-right) moved)
      (trans (group ((left ∘ W) ∘ back-small) right back-right)
        (trans (cong (((left ∘ W) ∘ back-small) ∘_) undo-right) (still-right _)))
    where
    -- all ∘ W = ((left ∘ W) ∘ back-small) ∘ right
    moved : all ∘ W ≡ ((left ∘ W) ∘ back-small) ∘ right
    moved =
      trans (cong (_∘ W) all-is)
        (trans (group left V W)
          (trans (cong (left ∘_) commute)
            (trans (sym (group left W V))
              (sym (trans (cong (((left ∘ W) ∘ back-small) ∘_) right-is)
                (trans (group (left ∘ W) back-small (small ∘ V))
                  (cong ((left ∘ W) ∘_)
                    (trans (sym (group back-small small V)) (trans (cong (_∘ V) undo-small) (still-left V))))))))))

------------------------------------------------------------------------
-- 2. Even steps

module _ {Length Energy : Set} (_⊕_ : Length → Length → Length)
  (_+_ : Energy → Energy → Energy)
  -- through c: energy through one piece of the front, up to shift c
  (through : Length → Energy) (shifted : Length → Energy → Energy)
  where

  even-steps :
    (∀ s c → through (c ⊕ s) ≡ shifted s (through c) + through s) →
    (∀ s c → shifted s (through c) ≡ through c) →
    ∀ c s → through (c ⊕ s) ≡ through c + through s
  even-steps cocycle commutes c s = trans (cocycle s c) (cong (_+ through s) (commutes s c))

------------------------------------------------------------------------
-- 3. The entropy of a side

module _ {Snapshot Cut : Set} (value : Cut → Nat)
  (Encloses : Snapshot → Cut → Set) (smallest : Snapshot → Nat)
  (smallest-is : ∀ s c → Encloses s c → smallest s ≤ value c)
  where

  never-above-edge : ∀ edge → (∀ s → Encloses s edge) → ∀ s → smallest s ≤ value edge
  never-above-edge edge in-all s = smallest-is s edge (in-all s)

  private
    below-zero : ∀ {n} → n ≤ zero → n ≡ zero
    below-zero z≤n = refl

  closed-world : ∀ no-cut → value no-cut ≡ zero → (∀ s → Encloses s no-cut) → ∀ s → smallest s ≡ zero
  closed-world no-cut nothing in-all s =
    below-zero (subst (smallest s ≤_) nothing (smallest-is s no-cut (in-all s)))
