{-# OPTIONS --safe --without-K #-}

module Wall1.OriginBirths where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; suc)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.SelfContainmentGenerativity
  using (⊥; ¬_; ⊤; tt; ⊥-elim; _×_; _,_; inl; inr; cong; trans; sym; Iso; iso; iso-to-inj)
open Iso
open import Wall1.Marginal using (Dec)
open import Wall1.Commitment using (System; Strict; module Reach)
open import Wall1.SnapshotExchange using (Record; module Births)
open import Wall1.OriginSites using (module Residual)
import Wall1.OriginHandoff as H

-- Externally decidable recognition of the two particular endpoints
-- suffices. No chosen ordering, product display or object Bool.
module Exchange {Y O : Set} (read : Y → O) (y z : Y)
                (dy : ∀ t → Dec (t ≡ y)) (dz : ∀ t → Dec (t ≡ z))
                (diff : ¬ (z ≡ y)) (common : read z ≡ read y) where
  swap : Y → Y
  swap t with dy t | dz t
  ... | inl _ | _ = z
  ... | inr _ | inl _ = y
  ... | inr _ | inr _ = t

  first : swap y ≡ z
  first with dy y | dz y
  ... | inl _ | _ = refl
  ... | inr n | _ = ⊥-elim (n refl)

  second : swap z ≡ y
  second with dy z | dz z
  ... | inl p | _ = ⊥-elim (diff p)
  ... | inr _ | inl _ = refl
  ... | inr _ | inr n = ⊥-elim (n refl)

  twice : ∀ t → swap (swap t) ≡ t
  twice t with dy t | dz t
  ... | inl p | _ = trans second (sym p)
  ... | inr _ | inl p = trans first (sym p)
  ... | inr n | inr m with dy t | dz t
  ...   | inl p | _ = ⊥-elim (n p)
  ...   | inr _ | inl p = ⊥-elim (m p)
  ...   | inr _ | inr _ = refl

  over : ∀ t → read (swap t) ≡ read t
  over t with dy t | dz t
  ... | inl p | _ = trans common (cong read (sym p))
  ... | inr _ | inl p = trans (sym common) (cong read (sym p))
  ... | inr _ | inr _ = refl

  exchange = iso swap swap twice twice

module Fiber {X Y O : Set} (anchor : Iso X Y) (read : Y → O) (x : X) where
  module R = Residual anchor read x
  open R using (Motion; y)

  Alternative = Σ Y (λ z → (read z ≡ read y) × ¬ (z ≡ y))

  necessary : Motion → Alternative
  necessary (h , ok , n) = to h y , ok y , n

  sufficient : (∀ t u → Dec (t ≡ u)) → Alternative → Motion
  sufficient dec (z , eq , n) =
    S.exchange , S.over , λ p → n (trans (sym S.first) p)
    where module S = Exchange read y z (λ t → dec t y) (λ t → dec t z) n eq

  -- A decidable later hit test yields a retract, not a conclusion
  -- that the whole operation space has only two inhabitants.
  module Distinguish (dy : ∀ t → Dec (t ≡ y)) (m : Motion) where
    module G = R.Persist.Outcome m
    open R.Full.A using (Op)
    open G using (meet; apart; hits; misses)
    ask : Op → Bool
    ask op with dy (to (fst op) x)
    ... | inl _ = true
    ... | inr _ = false

    choose : Bool → Op
    choose true = meet
    choose false = apart

    retract : ∀ b → ask (choose b) ≡ b
    retract true with dy (to (fst meet) x)
    ... | inl _ = refl
    ... | inr n = ⊥-elim (n hits)
    retract false with dy (to (fst apart) x)
    ... | inl p = ⊥-elim (misses p)
    ... | inr _ = refl

-- The two witnesses can come from two strict commitments on one trace.
-- The displayed temporal test on their export is explicit. No owner
-- inequality, preselected two-element answer type, or loop is assumed.
module History (S : System) (strict : Strict S) {n m : Nat} {h k l : System.H S}
               (t : Reach.Steps S (suc n) h k) (u : Reach.Steps S (suc m) k l)
               {X : Set} (emit : Record S l → X) (was : X → Set)
               (sound : ∀ r → was (emit r) → System.Holds S k (fst r))
               (complete : ∀ r → System.Holds S k (fst r) → was (emit r)) where
  module B = Births S strict t u
  first = emit B.early
  second = emit B.late
  different : ¬ (first ≡ second)
  different = B.projected emit was (complete B.early) (sound B.late)

  -- Assume independent producer substitutions on the handoff. This
  -- is a test of a particular license, not a theorem about all seals.
  module Service {Y : Set} (f : X → Y)
                 (inj : ∀ {v w} → f v ≡ f w → v ≡ w) where
    module C = H.Channel f (λ b → b) (λ _ _ → ⊤) (λ _ → tt) (λ _ _ → tt)
    module P = C.Port C.Law.minimal

    module Served (run : P.S.Honored) {O : Set} (read : Y → O)
                  (common : read (f second) ≡ read (f first))
                  (d₁ : ∀ z → Dec (z ≡ f first))
                  (d₂ : ∀ z → Dec (z ≡ f second)) where
      anchor : Iso X Y
      anchor = P.independent-iso (λ _ _ → tt) tt run (λ p → p) inj

      module F = Fiber anchor read first
      module E = Exchange read (f first) (f second) d₁ d₂
                         (λ p → different (inj (sym p))) common

      motion : F.R.Motion
      motion = E.exchange , E.over , λ p → different (inj (trans (sym p) E.first))

      -- Requires the persistent old permissions of Residual.Persist.
      module Result = F.Distinguish d₁ motion
      open Result public using (choose; ask; retract)
      open Result.G public using (branches; transport-data; distinct; unstable)
