{-# OPTIONS --safe --without-K #-}

module Wall1.OccupiedSlots where

open import Agda.Builtin.Equality using (_≡_; refl)
open import LawV2.SelfContainmentGenerativity
  using (⊥; ¬_; _×_; _,_; sym; trans; cong; Iso; iso; Injective)
open _×_ using (proj₁; proj₂)
open Iso
import Wall1.SlotDelivery as D

-- A legible incoming pair (a,b) and an already populated receiving
-- pair (b,c) have a shared occurrence, not a vacant second slot.
-- Every independent choice is to survive in ONE joint record.
module Joint (A B C : Set) where
  Three = A × (B × C)

  left : Three → A × B
  left (a , (b , c)) = a , b
  right : Three → B × C
  right = proj₂

  -- The free joint observation is the pullback of the two readings.
  -- Give the compatible views of any test family. Read the union
  -- uniquely, without identifying either unshared position.
  module Read {T : Set} (l : T → A × B) (r : T → B × C)
              (agree : ∀ t → proj₂ (l t) ≡ proj₁ (r t)) where
    both : T → Three
    both t = proj₁ (l t) , r t

    onL : ∀ t → left (both t) ≡ l t
    onL t = cong (λ b → proj₁ (l t) , b) (sym (agree t))
    onR : ∀ t → right (both t) ≡ r t
    onR t = refl

    unique : (f : T → Three) → (∀ t → left (f t) ≡ l t) →
             (∀ t → right (f t) ≡ r t) → ∀ t → f t ≡ both t
    unique f p q t = trans (cong (λ a → a , right (f t)) (cong proj₁ (p t)))
                           (cong (λ bc → proj₁ (l t) , bc) (q t))

  -- Every lossless representation of independent choices contains
  -- a copy of the triple. If the two old views detect all distinctions
  -- it is isomorphic to that copy.
  module Storage {T : Set} (l : T → A × B) (r : T → B × C)
                 (agree : ∀ t → proj₂ (l t) ≡ proj₁ (r t))
                 (write : Three → T)
                 (L : ∀ w → l (write w) ≡ left w)
                 (R : ∀ w → r (write w) ≡ right w) where
    module U = Read l r agree
    module V = Read left right (λ _ → refl)

    recover : ∀ w → U.both (write w) ≡ w
    recover = V.unique (λ w → U.both (write w))
      (λ w → trans (U.onL (write w)) (L w)) R

    faithful : Injective write
    faithful {u} {v} p = trans (sym (recover u)) (trans (cong U.both p) (recover v))

    minimal : (∀ u v → l u ≡ l v → r u ≡ r v → u ≡ v) → Iso Three T
    minimal determine = iso write U.both
      (λ t → determine _ _ (trans (L (U.both t)) (U.onL t)) (R (U.both t))) recover

  -- Holding the actual receiving pair fixed leaves its two positions
  -- unable to recover independently variable incoming information.
  occupied : (b : B) (c : C) (read : B × C → A) →
             ((a : A) → read (right (a , (b , c))) ≡ a) → (x y : A) → x ≡ y
  occupied b c read ok x y = trans (sym (ok x)) (ok y)

  -- Even an implementation with hidden storage needs at least
  -- distinguishable hidden states over the SAME recipient pair.
  room : {T : Set} (wrap : Three → T) (save : T → A)
         (good : ∀ a b c → save (wrap (a , (b , c))) ≡ a) →
         ∀ b c → Injective (λ a → wrap (a , (b , c)))
  room wrap save good b c {a} {a′} p =
    trans (sym (good a b c)) (trans (cong save p) (good a′ b c))

-- For the two-slot uniform contract the exact compatibility condition
-- at a particular receiving pair is already equality of both residuals.
module Existing (d : D.Read) (law : D.Uniform d) (trial : D.Request.Generic d) where
  module R = D.Request d
  module F = R.Solved law trial

  necessary : ∀ {X} (x y z : X) → R.Answers (x , y) (y , z) → z ≡ x
  necessary x y z ok = cong proj₂ (F.forced (x , y) (y , z) ok)

  sufficient : ∀ {X} (x y z : X) → z ≡ x → R.Answers (x , y) (y , z)
  sufficient x y .x refl = refl , F.forced-read _ (y , x)

  veto : ∀ {X} (x y z : X) → ¬ (z ≡ x) → ¬ R.Answers (x , y) (y , z)
  veto x y z ne ok = ne (necessary x y z ok)

-- A useful sufficient condition for side-channel-free recovery. A
-- read of the joint state constant on each visible fiber descends
-- whenever the visible pairs have an executable preparation.
module Descend {T V A : Set} (view : T → V) (read : T → A)
               (prepare : V → T) (ok : ∀ v → view (prepare v) ≡ v) where
  visible : V → A
  visible v = read (prepare v)

  descends : (∀ u w → view u ≡ view w → read u ≡ read w) →
             ∀ t → visible (view t) ≡ read t
  descends invariant t = invariant (prepare (view t)) t (ok (view t))

  necessary : (f : V → A) → (∀ t → f (view t) ≡ read t) →
              ∀ u w → view u ≡ view w → read u ≡ read w
  necessary f same u w eq = trans (sym (same u)) (trans (cong f eq) (same w))
