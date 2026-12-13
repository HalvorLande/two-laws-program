{-# OPTIONS --safe --without-K #-}

module Wall1.ResidualDebt where

-- S0 is the live-debt branch. Its acceptance record describes one
-- candidate over one basis. Relating that payment to a later basis
-- needs a public judgement match and sound replay of the chosen proofs.
-- Neither a shared spelling nor membership in the same clause kind
-- supplies such a match.

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.SelfContainmentGenerativity
  using (⊥; ⊤; tt; ¬_; _×_; _,_; _⊎_; inl; inr; subst
        ; GuardedStep; TotalDischarge; DemandConnected; AcceptS0
        ; module ReachableTwoStepCountermodel)
open import LawV2.ContextualInternalizationAndCensus
  using (HistoryWeakening; halt-at-certified-debt-freedom)
open import Wall1.TwoRegimes
  using (Survey; read-known; module Split; module ReturnToOpen; Proposal)

-- All conclusions are relative to the specified matching relation.
-- It may be many-to-many and need not decide identity. To read Fresh
-- as genuinely new, Same must cover every inherited public alias.
module Residual (H : GuardedStep) (Before : Set)
                (Same : Before → GuardedStep.Obligation H → Set)
                (settled : ∀ o q → Same o q → GuardedStep.DerivableInB H q) where
  open GuardedStep H

  Inherited Fresh : Obligation → Set
  Inherited q = Σ Before (λ o → Same o q)
  Fresh q = ¬ Inherited q

  live-fresh : ∀ q → UnderivInB q → Fresh q
  live-fresh q u (o , p) = disp-disjoint q (settled o q p) u

  next-root : AcceptS0 H → Σ Obligation (λ q → UnderivInB q × Fresh q)
  next-root a = live-obl , (live-underiv , live-fresh live-obl live-underiv)
    where open AcceptS0 a

  -- Retain the exact dependency witness, including the choice of proof
  -- and its underivability evidence. The root is fresh. This conclusion
  -- does not say the clause or its underlying capability is novel.
  Support : TotalDischarge H → Clause → Set
  Support d k = Σ Obligation (λ q → Σ (UnderivInB q) (λ u → Fresh q × UsesClause (d q u) k))

  paid-support : (d : TotalDischarge H) → DemandConnected H d →
                 ∀ k → IsPaid k → Support d k
  paid-support d connected k paid with connected k paid
  ... | q , u , use = q , u , (live-fresh q u , use)

  -- A single paid clause supported only by old questions suffices
  -- to refute connection, even in a census with other fresh debts.
  old-only : (d : TotalDischarge H) → ∀ k → IsPaid k →
             (∀ q u → UsesClause (d q u) k → Inherited q) → ¬ DemandConnected H d
  old-only d k paid prior connected with paid-support d connected k paid
  ... | q , u , (fresh , use) = fresh (prior q u use)

  no-repeat : ((q : Obligation) → Inherited q) → ¬ AcceptS0 H
  no-repeat cover a with next-root a
  ... | q , (_ , fresh) = fresh (cover q)

  no-paid : ((q : Obligation) → Inherited q) →
            (d : TotalDischarge H) → DemandConnected H d → ∀ k → ¬ IsPaid k
  no-paid cover = halt-at-certified-debt-freedom H
    (λ q → settled (fst (cover q)) q (snd (cover q)))

-- The export test may be specific to this actual seal. Only the
-- selected discharges have to pass it. Counterfactual proofs in other
-- candidate extensions are not thereby promoted to public derivations.
module Payment (G H : GuardedStep) (a : AcceptS0 G)
               (Same : GuardedStep.Obligation G → GuardedStep.Obligation H → Set)
               (Recorded : (o : GuardedStep.Obligation G) → GuardedStep.DischargeProof G o → Set)
               (commit : ∀ o u → Recorded o (AcceptS0.total-discharge a o u))
               (replay : ∀ o q → Same o q → ∀ p → Recorded o p → GuardedStep.DerivableInB H q)
               where
  module B = GuardedStep G
  module N = GuardedStep H
  module A = AcceptS0 a

  -- Every certified old debt is settled. No assumption that all other
  -- old questions are classified is necessary for this weaker result.
  paid : ∀ o q → Same o q → B.UnderivInB o → N.DerivableInB q
  paid o q eq u = replay o q eq (A.total-discharge o u) (commit o u)

  module OldLive = Residual H (Σ B.Obligation B.UnderivInB)
    (λ b q → Same (fst b) q) (λ b q eq → paid (fst b) q eq (snd b))

  -- Including the previously derivable questions needs two more inputs.
  module All (classify : ∀ o → B.DerivableInB o ⊎ B.UnderivInB o)
             (weaken : ∀ o q → Same o q → B.DerivableInB o → N.DerivableInB q) where
    settled : ∀ o q → Same o q → N.DerivableInB q
    settled o q eq with classify o
    ... | inl d = weaken o q eq d
    ... | inr u = paid o q eq u

    open Residual H B.Obligation Same settled public

  module Audited (s : Survey (Split.history G)) (cert : Survey.Complete s)
                 (weaken : ∀ o q → Same o q → B.DerivableInB o → N.DerivableInB q) =
    All (λ o → read-known (Survey.report s o) (_×_.proj₂ cert o)) weaken

-- A concrete way to supply the transport hypotheses. Key must keep
-- the public inputs, scope and demanded computation linked. The key
-- maps may identify different presentations of one judgement.
module Ledger {Key : Set} (W : HistoryWeakening Key)
              (G H : GuardedStep) (a : AcceptS0 G)
              (old : GuardedStep.Obligation G → Key)
              (new : GuardedStep.Obligation H → Key)
              (before : ∀ o → GuardedStep.DerivableInB G o → HistoryWeakening.DerivBefore W (old o))
              (publish : ∀ o → GuardedStep.DischargeProof G o → HistoryWeakening.DerivAfter W (old o))
              (read : ∀ q → HistoryWeakening.DerivAfter W (new q) → GuardedStep.DerivableInB H q)
              where
  open HistoryWeakening W

  -- This instance allows every discharge proof of G in its own actual
  -- successor. Payment above also covers a selective export policy.
  module P = Payment G H a (λ o q → old o ≡ new q) (λ _ _ → ⊤) (λ _ _ → tt)
    (λ o q eq p _ → read q (subst DerivAfter eq (publish o p)))

  module Checked (s : Survey (Split.history G)) (cert : Survey.Complete s) =
    P.Audited s cert
      (λ o q eq d → read q (subst DerivAfter eq (deriv-monotone (old o) (before o d))))

-- Exercise the production two-step example, then the inherited-only
-- projection already checked in TwoRegimes. The first root has a
-- successor representative. Both clauses of step 2 have fresh support.
module Example where
  open ReachableTwoStepCountermodel
  module O = ReturnToOpen
  module B = GuardedStep step1-guarded

  image : S1Obl → S2Obl
  image obl-ctx-abs = obl-ctx-abs-paid

  module P = Payment step1-guarded step2-guarded step1-s0
    (λ o q → image o ≡ q) (λ _ _ → ⊤) (λ _ _ → tt)
    (λ { obl-ctx-abs .obl-ctx-abs-paid refl pf-abs _ → tt })

  module N = P.All (λ _ → inr tt) (λ _ _ _ ())

  old-cleared : S2Deriv obl-ctx-abs-paid
  old-cleared = N.settled obl-ctx-abs obl-ctx-abs-paid refl

  new-root : Σ S2Obl (λ q → S2Underiv q × N.Fresh q)
  new-root = N.next-root step2-accept-S0

  supports : (k : S2Clause) → N.Support s2-total k
  supports k = N.paid-support s2-total s2-demand-connected k tt

  -- If we keep exactly the inherited questions after step 2, there
  -- is no third S0 step. The open branch can still be eligible for this
  -- very proposal, as witnessed by ReturnToOpen.either.
  module Only = Residual (Proposal.guard O.new-offer) S2Obl _≡_
    (λ _ q _ → O.Next.paid-clear q)

  no-third-S0 : ¬ AcceptS0 (Proposal.guard O.new-offer)
  no-third-S0 = Only.no-repeat (λ q → q , refl)

  -- Control. Identity history weakening meets all its fields and the
  -- same GuardedStep is S0-acceptable at both ends. Nothing supplies
  -- publication of its counterfactual proof into this unchanged basis.
  idle : HistoryWeakening S1Obl
  idle = record
    { PresentBefore = λ _ → ⊤ ; PresentAfter = λ _ → ⊤
    ; DerivBefore = B.DerivableInB ; DerivAfter = B.DerivableInB
    ; UnderivBefore = B.UnderivInB ; UnderivAfter = B.UnderivInB
    ; disjoint-after = B.disp-disjoint
    ; activation-monotone = λ _ p → p ; deriv-monotone = λ _ d → d
    ; complete-after = λ _ _ → inr tt }

  cannot-publish : ¬ ((o : S1Obl) → S1Proof o → HistoryWeakening.DerivAfter idle o)
  cannot-publish f = f obl-ctx-abs (AcceptS0.total-discharge step1-s0 obl-ctx-abs tt)
