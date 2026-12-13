{-# OPTIONS --safe --without-K #-}

module Wall1.OriginSites where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.SelfContainmentGenerativity
  using (⊥; ¬_; ⊤; tt; _×_; _,_; cong; trans; sym; Injective; Iso; iso-to-inj)
open Iso
open import Wall1.Reconciliation using (module Pair; _then_; identity)
open import Wall1.ComparisonData using (Data)
import Wall1.OriginHandoff as H
import Wall1.DependentReplay as Replay

-- Compare presentations over the old shared observation read. The
-- landing at the later pin y is a separate, finer observation.
module Residual {X Y O : Set} (anchor : Iso X Y) (read : Y → O) (x : X) where
  open Pair X Y
  y = to anchor x

  Over : Link → Set
  Over g = ∀ u → read (to g u) ≡ read (to anchor u)

  Preserves : Iso Y Y → Set
  Preserves h = ∀ v → read (to h v) ≡ read v

  Motion : Set
  Motion = Σ (Iso Y Y) (λ h → Preserves h × ¬ (to h y ≡ y))

  -- Every competing alignment over the old record is the anchor
  -- followed by such a symmetry, pointwise. No choice of coordinates.
  relative : ∀ g → Over g → Preserves (post anchor g)
  relative g ok v = trans (ok (from anchor v)) (cong read (to-from anchor v))

  rigidity : Injective read → ¬ Motion
  rigidity inj (h , p , n) = n (inj (p y))

  -- The old policy can act on an unmarked target. The new permission
  -- concerns one fixed history, after the two pins are available.
  module Late (allow : Link → Set) (sound : ∀ g → allow g → Over g) where
    module A = Policy.At (λ _ → allow) x y
    open A

    -- A split implies motion with no closure or persistence hypothesis.
    necessary : Split → Motion
    necessary s = post anchor g , relative g (sound g (snd (Split.apart s))) ,
      λ p → Split.misses s (trans (sym (post-square anchor g x)) p)
      where g = fst (Split.apart s)

    no-old-test : (m n : Op) → ∀ u → read (to (fst m) u) ≡ read (to (fst n) u)
    no-old-test (f , p) (g , q) u = trans (sound f p u) (sym (sound g q u))

    -- An old permission persists as an ACTION, not merely as a
    -- name whose implementation can now depend on the target pin.
    module Early (old : Link → Set) (seed : old anchor)
                 (close : ∀ h → Preserves h → old (anchor then h))
                 (keep : ∀ g → old g → allow g) where
      sufficient : Motion → Split
      sufficient (h , ok , n) =
        split (anchor , keep anchor seed)
              ((anchor then h) , keep _ (close h ok)) refl n

      module Outcome (motion : Motion) where
        s = sufficient motion
        open Split s public

        -- Even a fixed public quotient of operations must keep both
        -- classes if a later client must still read the hit test.
        branches : (C : Set) (serialize : Op → C) (test : C → Set) →
                   (∀ m → Yes m → test (serialize m)) →
                   (∀ m → test (serialize m) → Yes m) →
                   ¬ (serialize meet ≡ serialize apart)
        branches = distinguish

        -- A blanket irreversible identification of these two actions
        -- before extension conflicts with preserving the later test.
        unstable : ¬ Stable (fst meet) (fst apart)
        unstable eq = inequivalent (eq x y)

        -- Different paths follow if replay is natural and this one
        -- observation is realized. No internal identity type assumed.
        distinct : {B : Set} {a b : B}
                   (run : Op → Replay.Run a b) →
                   (∀ m → Replay.Natural (run m)) →
                   (D : B → Set) (z : D a) (test : D b → Set) →
                   test (run meet D z) → ¬ test (run apart D z) →
                   ¬ (Replay.extract (run meet) ≡ Replay.extract (run apart))
        distinct = paths

        transport-data : Data X Y Op x y
        transport-data = diagram

  -- Concrete maximal old license. Recoding the anchor over the old
  -- record costs no extra permission. All those actions survive.
  module Full = Late Over (λ _ ok → ok)
  module Persist = Full.Early Over (λ _ → refl)
                   (λ h ok u → ok (to anchor u)) (λ _ ok → ok)

-- Start with just a forward action. Use the handoff theorem to obtain
-- the anchor. Compare the observation within one handoff to the one
-- common to ALL admissible actions.
module Joint {X Y O : Set} (f : X → Y) (obs : Y → O)
             (E : H.Pair Bool → H.Pair Bool → Set)
             (same : ∀ j → E j j)
             (join : ∀ {i j k} → E i j → E j k → E i k) where
  module C = H.Channel f obs E same join

  module Realized (p : C.Law.Policy) (mix : C.Law.Mix)
                  (e : E (H.slots false false) (H.slots true true))
                  (serve : C.Port.S.Honored p)
                  (faithful : Injective obs) (mono : Injective f) (x : X) where
    anchor : Iso X Y
    anchor = C.Port.independent-iso p mix e serve faithful mono

    module Same = Residual anchor obs x
    -- If the same faithful coordinate is fixed across links as well
    -- as used for delivery, even maximal admission cannot split.
    rigid : ¬ Same.Full.A.Split
    rigid s = Same.rigidity faithful (Same.Full.necessary s)

    module Shared {W : Set} (read : Y → W) where
      module R = Residual anchor read x
      iff : (R.Motion → R.Full.A.Split) × (R.Full.A.Split → R.Motion)
      iff = R.Persist.sufficient , R.Full.necessary
