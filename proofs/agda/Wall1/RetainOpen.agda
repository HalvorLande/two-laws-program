{-# OPTIONS --safe --without-K #-}

module Wall1.RetainOpen where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst)
open import LawV2.SelfContainmentGenerativity
  using (⊥; ⊥-elim; tt; ¬_; _×_; _,_; inr; cong; sym; trans; Iso; iso-to-inj)
open import Wall1.TwoRegimes using (Cone; module ReturnToOpen)
open import Wall1.TwoPins using (flip; moved; swap)
open import Wall1.OriginSites using (module Residual)
open import Wall1.Reconciliation using (identity)
open ReturnToOpen

-- Keep both cones, their costs and all gain judgments unchanged.
-- The external probe says which service an old position can request.
-- The selector has no field fixing this interpretation.
Probe = Bool → Bool

New : Probe → Bool → Bool → Set
New q b y = Cone.delta (cone 1) b (inr (q y))

exact : ∀ q b y → New q b y → q y ≡ b
exact q b y = _×_.proj₁

supply : ∀ q b y → q y ≡ b → New q b y
supply q b y p = p , λ ()

Break : Probe → Bool → Set
Break q b = Σ Bool (λ y → New q b y × ¬ New q b (flip y))

-- Even one such distinction implies that the probe separates the
-- two positions. Conversely any bijective indexing works at BOTH offers.
necessary : ∀ q b → Break q b → ¬ (q false ≡ q true)
necessary q b (false , hit , miss) eq =
  miss (supply q b true (trans (sym eq) (exact q b false hit)))
necessary q b (true , hit , miss) eq =
  miss (supply q b false (trans eq (exact q b true hit)))

-- Exact for the binary carrier. Even a single separating service
-- suffices to show the whole probe is nonconstant and conversely.
sufficient : ∀ q → ¬ (q false ≡ q true) → ∀ b → Break q b
sufficient q distinct b with q false in p | q true in r | b
... | false | false | _ = ⊥-elim (distinct refl)
... | true | true | _ = ⊥-elim (distinct refl)
... | false | true | false = false , supply q _ _ p , λ gain →
  moved false (trans (sym r) (exact q _ _ gain))
... | false | true | true = true , supply q _ _ r , λ gain →
  moved true (trans (sym p) (exact q _ _ gain))
... | true | false | false = true , supply q _ _ r , λ gain →
  moved false (trans (sym p) (exact q _ _ gain))
... | true | false | true = false , supply q _ _ p , λ gain →
  moved true (trans (sym r) (exact q _ _ gain))

module Indexed (e : Iso Bool Bool) where
  open Iso
  q = to e
  position = from e

  breaking : ∀ b → Low.Eligible b → Break q b
  breaking b _ = position b , supply q b _ (to-from e b) , λ gain →
    moved (position b) (iso-to-inj e
      (trans (exact q b _ gain) (sym (to-from e b))))

  -- The old anchor and the individually persistent links are explicit
  -- hypotheses of the comparison model. Eligibility supplies neither.
  module At (b : Bool) (ok : Low.Eligible b) where
    y = fst (breaking b ok)
    module R = Residual identity (λ (_ : Bool) → tt) y

    motion : R.Motion
    motion = swap , (λ _ → refl) , moved y

    split : R.Full.A.Split
    split = R.Persist.sufficient motion

module Linked = Indexed identity

-- Same actual offer b and same complete delta. A service chosen
-- independently of y cannot detect the old action, even if newly gained.
spectator : ∀ t b → Low.Eligible b → ¬ Break (λ _ → t) b
spectator t b _ h = necessary (λ _ → t) b h refl

paired : ∀ t b → Low.Eligible b × Break (λ y → y) b × ¬ Break (λ _ → t) b
paired t b = either b , Linked.breaking b (either b) , spectator t b (either b)

-- Eligibility and indexed tests are covariant under simultaneous
-- change. Selecting a distinguished point from fixed old data is not.
recode : ∀ b → Low.Eligible b → Low.Eligible (flip b)
recode b _ = either (flip b)

relabeled : ∀ b y → New (λ z → z) b y → New (λ z → z) (flip b) (flip y)
relabeled b y n = supply (λ z → z) _ _ (cong flip (exact (λ z → z) b y n))

no-selector : {V : Set} (act : V → V) (pick : V → Σ Bool Low.Eligible)
              (natural : ∀ v → fst (pick (act v)) ≡ flip (fst (pick v))) →
              ∀ v → act v ≡ v → ⊥
no-selector act pick natural v fixed =
  moved (fst (pick v)) (trans (sym (natural v)) (cong (λ u → fst (pick u)) fixed))

-- The original higher burden blocks every offer despite the same tests.
blocked : ∀ b → ¬ High.Eligible b
blocked = High.stops-exclude-steps high-burden-halts
