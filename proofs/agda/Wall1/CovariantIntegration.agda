{-# OPTIONS --safe --without-K #-}

module Wall1.CovariantIntegration where

open import Agda.Builtin.Sigma using (_,_)
open import Agda.Builtin.Bool using (Bool)
open import Agda.Builtin.Equality using (_≡_; refl)
open import LawV2.SelfContainmentGenerativity using (⊤; tt; ¬_; _×_; Iso; sym)
open _×_ using (proj₁)
open Iso
open import Wall1.RetainSeal using (module Archived)
open Archived using (State; old; forward; q)
open import Wall1.RetainFour using (Command; c; module Rule; hidden; commuting)
open import Wall1.TwoRegimes using (module ReturnToOpen)
open ReturnToOpen.Next using (successor-report)
import Wall1.CovariantFour as Four
import Wall1.CovariantSeal as S

before : S.History ⊤ Bool
before = record { State = State ; run = λ _ → forward q ; read = old }

after : Command → S.History (S.Extended ⊤) Bool
after g = S.integrate before (to g)

module At (a : S.Change before before) where
  h = S.Change.map a
  module A = Four.Action h (S.Change.visible a) (λ z → sym (S.Change.old a tt z))
  module B = S.Law successor-report successor-report c c A.choices A.tests
  module L = B.Over A.bridge a to to (λ _ _ p → p)

  module Winner (g : Command) (e : Rule.Eligible g) where
    module M = L.Image g e

    sibling : S.Change (after g) (after (A.conjugate g))
    sibling = M.seal

    eligible : Rule.Eligible (A.conjugate g)
    eligible = M.approved

    -- The symmetry group of this integrated presentation over the
    -- old operations and readings acts trivially on all four states.
    trivial : S.Stays a (to g) → ∀ z → to h z ≡ z
    trivial st = A.trivial g e (proj₁ (S.stabilizer a (to g)) st)

flip : S.Change before before
flip = S.change hidden (λ _ → refl) (λ _ _ → refl)

module Flip = At flip

-- A recoding exists to the sibling, but never to the very same
-- integrated action over this old flip.
lost : ∀ g → Rule.Eligible g → ¬ S.Stays flip (to g)
lost g e st = commuting g (proj₁ (S.stabilizer flip (to g)) st) e

no-renaming-over-id : ∀ g → Rule.Eligible g →
  (e : S.Change (after g) (after (Four.Flip.conjugate g))) →
  ¬ (∀ z → to (S.Change.map e) z ≡ z)
no-renaming-over-id g win e fixed = lost g win
  (S.compose (Flip.Winner.sibling g win) (S.undo e) , point)
  where
  point : ∀ z → from (S.Change.map e) (to hidden z) ≡ to hidden z
  point z = LawV2.SelfContainmentGenerativity.trans
    (sym (fixed (from (S.Change.map e) (to hidden z))))
    (to-from (S.Change.map e) (to hidden z))

-- A single-valued equivariant selector of concrete winners would give
-- this fixed point at the old history, already for the one flip.
no-fixed-winner : ∀ g → Rule.Eligible g →
  ¬ (∀ z → to (Four.Flip.conjugate g) z ≡ to g z)
no-fixed-winner g e fixed = lost g e
  (proj₂ (S.stabilizer flip (to g)) λ z →
    trans (sym (fixed (to hidden z))) (Four.Flip.square g z))
  where
  open _×_ using (proj₂)
  open LawV2.SelfContainmentGenerativity using (trans)

