{-# OPTIONS --safe --without-K #-}

-- Tilted cuts (collab message 063).
--
--   1. Two tilts make a turn. Each flat cut has two light fronts. A tilt
--      along one front grows under the flow of the cut, a tilt along the
--      other shrinks. Then flow and sideways tilt together give a rotation.
--   2. Chains. If each step moves the regions as geometry says, so does
--      any chain of steps. It is enough to join any two cuts by steps
--      between cuts that share a light front.
--   3. A motion does not depend on the chain by which it was reached. So a
--      chain that brings a cut back to itself brings its region back too.
--
-- What this does not say: that the light rays of a front are independent.
-- That is where the physics enters, and it is argued in the message.
module Opus.Tilted where

open import Agda.Builtin.Equality using (_≡_; refl)
open import LawV2.SelfContainmentGenerativity
  using (cong; sym; trans)

------------------------------------------------------------------------
-- 1. Two tilts make a turn

module _ {Generator : Set}
  (_+_ : Generator → Generator → Generator) (minus : Generator → Generator)
  (group : ∀ a b c → (a + b) + c ≡ a + (b + c))
  (order : ∀ a b → a + b ≡ b + a)
  (cancels : ∀ a b → (a + minus b) + b ≡ a)
  (minus-sum : ∀ a b → minus (a + minus b) ≡ b + minus a)
  -- bracket with the flow of one fixed cut
  (flow : Generator → Generator) (flow-sum : ∀ a b → flow (a + b) ≡ flow a + flow b)
  where

  private
    swap-inner : ∀ a b c d → (a + b) + (c + d) ≡ (a + c) + (b + d)
    swap-inner a b c d =
      trans (group a b (c + d))
        (trans (cong (a +_) (trans (sym (group b c d)) (trans (cong (_+ d) (order b c)) (group c b d))))
          (sym (group a c (b + d))))

  -- sideways: boost generator of a cut at right angles. turn: rotation.
  tilts-make-turns : ∀ sideways turn →
    flow (sideways + turn) ≡ sideways + turn →
    flow (sideways + minus turn) ≡ minus (sideways + minus turn) →
    flow ((sideways + turn) + (sideways + minus turn)) ≡ turn + turn
  tilts-make-turns sideways turn grows shrinks =
    trans (flow-sum (sideways + turn) (sideways + minus turn))
      (trans (trans (cong (_+ flow (sideways + minus turn)) grows) (cong ((sideways + turn) +_) shrinks))
        (trans (cong ((sideways + turn) +_) (minus-sum sideways turn))
          (trans (swap-inner sideways turn turn (minus sideways))
            (trans (order (sideways + turn) (turn + minus sideways))
              (trans (sym (group (turn + minus sideways) sideways turn))
                (cong (_+ turn) (cancels turn sideways)))))))

------------------------------------------------------------------------
-- 2. Chains

module _ {Move Cut Region : Set}
  (_∘_ : Move → Move → Move)
  (move-cut : Move → Cut → Cut) (move : Move → Region → Region)
  (cut-after : ∀ g h c → move-cut (g ∘ h) c ≡ move-cut g (move-cut h c))
  (after : ∀ g h r → move (g ∘ h) r ≡ move g (move h r))
  (region : Cut → Region)
  where

  -- g moves the region of c to the region of the moved cut
  Geometric : Move → Cut → Set
  Geometric g c = move g (region c) ≡ region (move-cut g c)

  data Chain (Step : Move → Cut → Set) : Move → Cut → Set where
    one  : ∀ {g c} → Step g c → Chain Step g c
    then : ∀ {g h c} → Step g (move-cut h c) → Chain Step h c → Chain Step (g ∘ h) c

  chain-is-geometric : ∀ {Step} → (∀ {g c} → Step g c → Geometric g c) →
    ∀ {g c} → Chain Step g c → Geometric g c
  chain-is-geometric step (one s) = step s
  chain-is-geometric step (then {g} {h} {c} s rest) =
    trans (after g h (region c))
      (trans (cong (move g) (chain-is-geometric step rest))
        (trans (step s) (cong region (sym (cut-after g h c)))))

  -- "Every motion can be reached from every cut by steps along shared fronts."
  all-motions : ∀ {Step} → (∀ {g c} → Step g c → Geometric g c) →
    (∀ g c → Chain Step g c) → ∀ g c → Geometric g c
  all-motions step reach g c = chain-is-geometric step (reach g c)

------------------------------------------------------------------------
-- 3. Coming back

  back-to-itself : ∀ {Step} → (∀ {g c} → Step g c → Geometric g c) →
    ∀ {g c} → Chain Step g c → move-cut g c ≡ c → move g (region c) ≡ region c
  back-to-itself step chain round = trans (chain-is-geometric step chain) (cong region round)
