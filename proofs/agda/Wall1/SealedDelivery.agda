{-# OPTIONS --safe --without-K #-}

module Wall1.SealedDelivery where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.SelfContainmentGenerativity
  using (⊥; ⊤; tt; ¬_; _×_; _,_; cong; trans; sym; subst; Iso)
open Iso
open import Wall1.Reconciliation using (module Pair)
open import Wall1.OccludedReceipt using (module Service)
open import Wall1.FirstStep using (Response)
import Wall1.PrivateFrames as Relay
import Wall1.TwoPins as Two

-- One fixed old request has a certified answer w. Each history
-- interprets the same old computation correctly. Is that enough
-- for two histories to agree on the result at a receiving interface?
module Readout {H W D : Set} (w : W) (run : H → W)
               (public-law : (h : H) → run h ≡ w)
               (decode : H → W → D) where
  land : H → D
  land h = decode h (run h)

  at-code : (h : H) → land h ≡ decode h w
  at-code h = cong (decode h) (public-law h)

  -- Necessary and sufficient on the reached code. The action away
  -- from w can change arbitrarily.
  sufficient : (h k : H) → decode h w ≡ decode k w → land h ≡ land k
  sufficient h k p = trans (at-code h) (trans p (sym (at-code k)))

  necessary : (h k : H) → land h ≡ land k → decode h w ≡ decode k w
  necessary h k p = trans (sym (at-code h)) (trans p (at-code k))

  -- One old observable may suffice even without a stable decoder.
  probe : {O : Set} (read : D → O) (answer : O) →
          ((h : H) → read (decode h w) ≡ answer) →
          (h k : H) → read (land h) ≡ read (land k)
  probe read answer p h k =
    trans (cong read (at-code h)) (trans (p h) (sym (trans (cong read (at-code k)) (p k))))

-- An end-to-end positive bridge. A documented computation and a
-- fixed observation are kept by the new realizations. The contract
-- applies only to histories that actually have a lawful continuation.
module OnOverlap {X Y : Set} (x : X) (allow : Y → Iso X Y → Set)
                 (cov : Pair.Policy.Covariant X Y allow)
                 (Legal : Y → Set) where
  open Pair X Y
  module P = Policy allow
  module S = Service x allow cov

  -- One particular proposed action, with private implementation
  -- details, need not be identical in the different realizations.
  Run = (y : Y) → Legal y → P.At.Op x y

  module Call {W : Set} (w : W) (run : Run) (read : Y → W)
              (law : (y : Y) (p : Legal y) → read (to (fst (run y p)) x) ≡ w) where
    split : (y v : Y) (p : Legal y) (q : Legal v) →
            P.At.Yes x y (run y p) → ¬ (read y ≡ read v) →
            (b : Iso Y Y) → to b v ≡ y → P.At.Split x y
    split y v p q hit diff = S.At.probe y read v diff (run y p) hit (run v q)
                               (trans (law y p) (sym (law v q)))

    -- A law permitting alignment only restricts which private
    -- choices may extend this public history.
    restrict : ((y : Y) (p : Legal y) → P.At.Yes x y (run y p)) →
               (v : Y) → ¬ (read v ≡ w) → ¬ Legal v
    restrict aligns v ne q = ne (trans (sym (cong read (aligns v q))) (law v q))

    -- If the test identifies its one advertised result, the first
    -- hit is a consequence rather than another required field.
    calibrated : (y : Y) (p : Legal y) →
      ((t : Y) → read t ≡ w → t ≡ y) → P.At.Yes x y (run y p)
    calibrated y p single = single _ (law y p)

    -- A durable repeatable record may move to a new carrier, provided
    -- the old observable can still be decoded. This does not derive
    -- availability of the call at a history lacking a legal continuation.
    lossless : {R : Y → Set} (encode : (y : Y) → Y → R y)
               (recover : (y : Y) → R y → W) →
               ((y t : Y) → recover y (encode y t) ≡ read t) →
               (y : Y) (p : Legal y) →
               recover y (encode y (to (fst (run y p)) x)) ≡ w
    lossless encode recover ok y p = trans (ok y _) (law y p)

  -- Two comparisons as alternatives do not justify their joint
  -- actualization as one unique refinement of the very same overlap.
  module Common (y : Y) (Joint : Set) (rep : Joint → P.At.Op x y)
                (unique : (u v : Joint) → Same x y (fst (rep u)) (fst (rep v))) where
    incompatible : (u v : Joint) → P.At.Yes x y (rep u) → ¬ P.At.Yes x y (rep v) → ⊥
    incompatible u v hit miss = miss (carry (unique u v) hit)

-- Both readings use the SAME unit beta response and the SAME old
-- input on every trial. Only the decoder and the scope of the public
-- output equation differ. Bool is a metatheoretic test, not a B3 code.
module UnitExperiment (x : Bool) where
  open Pair Bool Bool
  unit-response : Response ⊤ tt
  Response.use unit-response P b tt = b
  Response.compute unit-response P b = refl

  module With (answer : Response ⊤ tt) where
    old : Bool → Bool
    old b = Response.use answer (λ _ → Bool) b tt

    -- First seal the wire meaning of "marked". Each new decoder is
    -- a bijection and the two local changes compose with trivial return.
    module Relative where
      slot : Bool → Bool → Bool
      slot y = from (Relay.frame y)

      module R = Readout true (λ _ → old true)
        (λ _ → Response.compute answer (λ _ → Bool) true) slot

      arrives-at-pin : (y : Bool) → R.land y ≡ y
      arrives-at-pin y = trans (R.at-code y)
        (trans (cong (slot y) (sym (Two.yes x))) (Relay.hits x y))

      changes : ¬ (R.land false ≡ R.land true)
      changes p = different (trans (sym (arrives-at-pin false)) (trans p (arrives-at-pin true)))
        where
        different : ¬ (false ≡ true)
        different ()

      public-restored : (y : Bool) → to (Relay.frame y) (R.land y) ≡ true
      public-restored y = trans (to-from (Relay.frame y) (old true))
                           (Response.compute answer (λ _ → Bool) true)

      no-second : (y : Bool) → ¬ Policy.At.Split (Relay.Implements x) x y
      no-second = Relay.At.no-split x

    -- Now a request carries an address. It is supplied, not selected
    -- canonically. At the public slot observation the SAME beta
    -- equation can determine a comparison split or rule out a history.
    module Addressed (z : Bool) (allow : Bool → Link → Set)
                     (cov : Policy.Covariant allow) (Legal : Bool → Set) where
      module O = OnOverlap x allow cov Legal

      module Realized (run : O.Run)
                      (lands : ∀ y p → to (fst (run y p)) x ≡ old z) where
        module C = O.Call z run (λ v → v)
          (λ y p → trans (lands y p) (Response.compute answer (λ _ → Bool) z))

        -- If both independent commitments extend this same interface,
        -- there are two distinguishable comparisons at one history.
        both : Legal z → Legal (Two.flip z) → Policy.At.Split allow x z
        both p q = C.split z (Two.flip z) p q (C.calibrated z p (λ t h → h))
          (λ e → Two.moved z (sym e)) Two.swap (Relay.twice false z)

        -- If the second is unavailable, the other extension is blocked.
        blocked : Legal z → ¬ Policy.At.Split allow x z → ¬ Legal (Two.flip z)
        blocked p no q = no (both p q)

  module Concrete = With unit-response

  -- Control. A legitimate common-seal domain may contain only the
  -- compatible private commitment. No fixed target address is built
  -- into the underlying alignment policy.
  module Restricted (z : Bool) where
    module A = Concrete.Addressed z (Relay.Implements x) (Relay.At.covariant x) (λ y → y ≡ z)
    module R = A.Realized (λ y _ → Relay.At.possible x y)
                         (λ y p → trans (Relay.hits x y) p)

    excludes : ¬ (Two.flip z ≡ z)
    excludes = R.blocked refl (Relay.At.no-split x z)

  -- Positive control. The input z is a request parameter and both
  -- marks stay admissible. All the resulting rules can be run.
  module Unrestricted (z : Bool) where
    permit : Bool → Link → Set
    permit _ _ = ⊤

    module A = Concrete.Addressed z permit (λ _ _ _ _ _ _ → tt) (λ _ → ⊤)
    module R = A.Realized (λ y _ → Relay.relay x z , tt)
                          (λ y p → Relay.hits x z)

    comparisons : Policy.At.Split permit x z
    comparisons = R.both tt tt
