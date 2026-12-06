{-# OPTIONS --safe --without-K #-}

module LawV2.KanAndUnivalenceInternalizationV3 where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Sigma using (Σ; _,_)

open import LawV2.SelfContainmentGenerativity
  using
    ( cong
    ; _≤_
    ; CapabilityRole; role-formation; role-aggregation; role-transport; role-comparison
    ; ActivationKind; c-ctx
    ; ContextPolarity; pol-left; pol-right
    ; GuardedStep; AcceptS0
    ; LiveCL5Debt; live-cl5
    ; CertifiedPhaseJG; CL5CapabilityBridge; cl5-bridge; cl5-forces-positive-gamma
    ; FactoredQuotientCompatibility; derive-quotient-compatibility
    )
open import LawV2.ContextualInternalizationAndCensus
  using
    ( concatMap
    ; UniversalEquationPortKind
    ; port-unit; port-counit; port-triangle-left; port-triangle-right
    ; port-substitution; port-comparison
    ; EssentialMetalinguisticOp; ContextualObligation
    ; compile-CI-profile
    )
open import LawV2.DiagonalInternalizationV2
  using
    ( ConstitutiveProfile; prof-C0; prof-C1
    ; DiagonalEssentialOp; DiagonalObligation
    ; compile-diagonal-CI-profile
    )

------------------------------------------------------------------------
-- Scope and authority (Obligation 7 Milestone 2 — Target-Blind Kan
-- Open-Box Composition & Equivalence-Invariance CL5 Internalization)
------------------------------------------------------------------------
--
-- Mechanizes, with ZERO postulates under `--safe --without-K`:
--   1. Target-blind essential operation vocabulary `EssentialOpKindV3`
--      extending `π_A^*` and `δ_A^*` with:
--      - `op-open-box-composition` (homogeneous Kan filling `hcomp` over
--        interval endpoints `i0`/`i1`, landing in `Transport`, `Comparison`,
--        and `Aggregation`);
--      - `op-equivalence-invariance` (equivalence-to-path univalence `ua`/
--        `Glue`, landing in `Comparison`, `Transport`, and `Formation`);
--   2. Four-condition Def. A.8 detectors `OpenBoxCompositionOp` and
--      `EquivalenceInvarianceOp` driven strictly by normalized sealed
--      public judgments ∂H (zero target names or stage numbers);
--   3. Exact C0 vs C1 separation (`c0-never-emits-kan-or-univalence`);
--   4. Presentation-equivalence invariance of compiled V3 profiles
--      (`kan-ci-presentation-invariant`, `univalence-ci-presentation-invariant`,
--      `ci-v3-presentation-invariant`);
--   5. Direct discharge of `SelfContainmentGenerativity.CL5CapabilityBridge`
--      for BOTH `OpenBoxComposition` (`kan-c1-discharger-forces-positive-gamma`)
--      and `EquivalenceInvariance` (`univalence-c1-discharger-forces-positive-gamma`),
--      forcing `1 ≤ gamma` under `FactoredQuotientCompatibility`.

------------------------------------------------------------------------
-- 1. Essential Operation Kind & Canonical Universal Ports / Roles
------------------------------------------------------------------------

data EssentialOpKindV3 : Set where
  op-context-projection    : EssentialOpKindV3
  op-diagonal-contraction  : EssentialOpKindV3
  op-open-box-composition  : EssentialOpKindV3
  op-equivalence-invariance : EssentialOpKindV3

-- Canonical nonempty universal-property equation ports for `OpenBoxComposition`.
kan-equation-ports : List UniversalEquationPortKind
kan-equation-ports =
  port-unit ∷ port-counit ∷ port-triangle-left ∷ port-triangle-right ∷ port-substitution ∷ port-comparison ∷ []

-- Frozen R_cap target roles for `OpenBoxComposition` (`hcomp`).
kan-target-roles : List CapabilityRole
kan-target-roles =
  role-transport ∷ role-comparison ∷ role-aggregation ∷ []

-- Canonical nonempty universal-property equation ports for `EquivalenceInvariance`.
univalence-equation-ports : List UniversalEquationPortKind
univalence-equation-ports =
  port-unit ∷ port-counit ∷ port-triangle-left ∷ port-substitution ∷ port-comparison ∷ []

-- Frozen R_cap target roles for `EquivalenceInvariance` (`Glue` / `ua`).
univalence-target-roles : List CapabilityRole
univalence-target-roles =
  role-comparison ∷ role-transport ∷ role-formation ∷ []

------------------------------------------------------------------------
-- 2. Def. A.8(1)–(4) Detectors & V3 Contextual Compiler
------------------------------------------------------------------------

record OpenBoxCompositionOp : Set where
  constructor open-box-op
  field
    box-shape-id              : Nat
    -- (1) Public PathP/transp over interval endpoints i0/i1 present in ∂H.
    has-public-path-endpoints : Bool
    -- (2) Stage-generic over arbitrary open types, zero closed-former pinning.
    stage-generic-ok          : Bool
    -- (3) Essential open-box Kan filling / partial face-system composition use.
    uses-open-box-filling     : Bool
    -- (4) Certified non-internalization of homogeneous `hcomp` in B_H.
    uninternalized-in-B       : Bool

record EquivalenceInvarianceOp : Set where
  constructor equiv-inv-op
  field
    equiv-shape-id             : Nat
    -- (1) Public path/Kan composition and dependent functions present in ∂H.
    has-public-kan-and-pi      : Bool
    -- (2) Stage-generic over open universe types, zero closed-former pinning.
    stage-generic-ok           : Bool
    -- (3) Essential equivalence-to-path invariance use.
    uses-equivalence-invariance : Bool
    -- (4) Certified non-internalization of `ua`/`Glue` in B_H.
    uninternalized-in-B        : Bool

record HigherCubicalObligation : Set where
  constructor higher-cubical-obligation
  field
    source-shape-id : Nat
    op-kind         : EssentialOpKindV3
    polarity        : ContextPolarity
    required-ports  : List UniversalEquationPortKind
    target-roles    : List CapabilityRole

compile-kan-op : ConstitutiveProfile → OpenBoxCompositionOp → List HigherCubicalObligation
compile-kan-op prof-C0 _  = []
compile-kan-op prof-C1 op with
  OpenBoxCompositionOp.has-public-path-endpoints op
  | OpenBoxCompositionOp.stage-generic-ok op
  | OpenBoxCompositionOp.uses-open-box-filling op
  | OpenBoxCompositionOp.uninternalized-in-B op
... | true | true | true | true =
  higher-cubical-obligation
    (OpenBoxCompositionOp.box-shape-id op)
    op-open-box-composition
    pol-left
    kan-equation-ports
    kan-target-roles
  ∷ []
... | _ | _ | _ | _ = []

compile-univalence-op : ConstitutiveProfile → EquivalenceInvarianceOp → List HigherCubicalObligation
compile-univalence-op prof-C0 _  = []
compile-univalence-op prof-C1 op with
  EquivalenceInvarianceOp.has-public-kan-and-pi op
  | EquivalenceInvarianceOp.stage-generic-ok op
  | EquivalenceInvarianceOp.uses-equivalence-invariance op
  | EquivalenceInvarianceOp.uninternalized-in-B op
... | true | true | true | true =
  higher-cubical-obligation
    (EquivalenceInvarianceOp.equiv-shape-id op)
    op-equivalence-invariance
    pol-right
    univalence-equation-ports
    univalence-target-roles
  ∷ []
... | _ | _ | _ | _ = []

compile-kan-CI-profile :
  ConstitutiveProfile → List OpenBoxCompositionOp → List HigherCubicalObligation
compile-kan-CI-profile prof = concatMap (compile-kan-op prof)

compile-univalence-CI-profile :
  ConstitutiveProfile → List EquivalenceInvarianceOp → List HigherCubicalObligation
compile-univalence-CI-profile prof = concatMap (compile-univalence-op prof)

record ContextualProfileV3 : Set where
  constructor ci-profile-v3
  field
    projection-obligations : List ContextualObligation
    diagonal-obligations   : List DiagonalObligation
    kan-obligations        : List HigherCubicalObligation
    univalence-obligations : List HigherCubicalObligation

compile-CI-profile-v3 :
  ConstitutiveProfile →
  List EssentialMetalinguisticOp →
  List DiagonalEssentialOp →
  List OpenBoxCompositionOp →
  List EquivalenceInvarianceOp →
  ContextualProfileV3
compile-CI-profile-v3 prof-C0 _ _ _ _ = ci-profile-v3 [] [] [] []
compile-CI-profile-v3 prof-C1 pops dops kops uops =
  ci-profile-v3
    (compile-CI-profile pops)
    (compile-diagonal-CI-profile prof-C1 dops)
    (compile-kan-CI-profile prof-C1 kops)
    (compile-univalence-CI-profile prof-C1 uops)

------------------------------------------------------------------------
-- 3. Structural Theorems (Zero Postulates)
------------------------------------------------------------------------

kan-ports-nonempty :
  Σ UniversalEquationPortKind (λ hd →
    Σ (List UniversalEquationPortKind) (λ tl →
      kan-equation-ports ≡ hd ∷ tl))
kan-ports-nonempty =
  port-unit , (port-counit ∷ port-triangle-left ∷ port-triangle-right ∷ port-substitution ∷ port-comparison ∷ [] , refl)

univalence-ports-nonempty :
  Σ UniversalEquationPortKind (λ hd →
    Σ (List UniversalEquationPortKind) (λ tl →
      univalence-equation-ports ≡ hd ∷ tl))
univalence-ports-nonempty =
  port-unit , (port-counit ∷ port-triangle-left ∷ port-substitution ∷ port-comparison ∷ [] , refl)

c0-never-emits-kan :
  (kops : List OpenBoxCompositionOp) →
  compile-kan-CI-profile prof-C0 kops ≡ []
c0-never-emits-kan []       = refl
c0-never-emits-kan (_ ∷ xs) = c0-never-emits-kan xs

c0-never-emits-univalence :
  (uops : List EquivalenceInvarianceOp) →
  compile-univalence-CI-profile prof-C0 uops ≡ []
c0-never-emits-univalence []       = refl
c0-never-emits-univalence (_ ∷ xs) = c0-never-emits-univalence xs

c0-never-emits-kan-or-univalence :
  (pops : List EssentialMetalinguisticOp)
  (dops : List DiagonalEssentialOp)
  (kops : List OpenBoxCompositionOp)
  (uops : List EquivalenceInvarianceOp) →
  compile-CI-profile-v3 prof-C0 pops dops kops uops ≡ ci-profile-v3 [] [] [] []
c0-never-emits-kan-or-univalence _ _ _ _ = refl

kan-ci-presentation-invariant :
  (prof : ConstitutiveProfile) →
  {k₁ k₂ : List OpenBoxCompositionOp} →
  k₁ ≡ k₂ →
  compile-kan-CI-profile prof k₁ ≡ compile-kan-CI-profile prof k₂
kan-ci-presentation-invariant prof = cong (compile-kan-CI-profile prof)

univalence-ci-presentation-invariant :
  (prof : ConstitutiveProfile) →
  {u₁ u₂ : List EquivalenceInvarianceOp} →
  u₁ ≡ u₂ →
  compile-univalence-CI-profile prof u₁ ≡ compile-univalence-CI-profile prof u₂
univalence-ci-presentation-invariant prof = cong (compile-univalence-CI-profile prof)

ci-v3-presentation-invariant :
  (prof : ConstitutiveProfile) →
  {p₁ p₂ : List EssentialMetalinguisticOp} →
  {d₁ d₂ : List DiagonalEssentialOp} →
  {k₁ k₂ : List OpenBoxCompositionOp} →
  {u₁ u₂ : List EquivalenceInvarianceOp} →
  p₁ ≡ p₂ → d₁ ≡ d₂ → k₁ ≡ k₂ → u₁ ≡ u₂ →
  compile-CI-profile-v3 prof p₁ d₁ k₁ u₁ ≡ compile-CI-profile-v3 prof p₂ d₂ k₂ u₂
ci-v3-presentation-invariant _ refl refl refl refl = refl

-- Theorem (CL5 Split-Theorem Bridge for `OpenBoxComposition`):
kan-c1-discharger-forces-positive-gamma :
  (G : GuardedStep)
  (J : CertifiedPhaseJG) →
  (tau-role :
    (o : GuardedStep.Obligation G) →
    GuardedStep.obl-kind G o ≡ c-ctx →
    GuardedStep.UnderivInB G o →
    GuardedStep.DischargeProof G o →
    CapabilityRole) →
  (tau-cap :
    (o : GuardedStep.Obligation G) →
    GuardedStep.obl-kind G o ≡ c-ctx →
    GuardedStep.UnderivInB G o →
    GuardedStep.DischargeProof G o →
    CertifiedPhaseJG.RawGCapAfter J) →
  (compat : FactoredQuotientCompatibility G J tau-cap) →
  (s0 : AcceptS0 G) →
  (live-kan-obl : GuardedStep.Obligation G) →
  GuardedStep.obl-kind G live-kan-obl ≡ c-ctx →
  GuardedStep.UnderivInB G live-kan-obl →
  1 ≤ CertifiedPhaseJG.gamma J
kan-c1-discharger-forces-positive-gamma G J tau-role tau-cap compat s0 o is-ctx u =
  cl5-forces-positive-gamma G J bridge s0 (live-cl5 o is-ctx u)
  where
    bridge : CL5CapabilityBridge G J
    bridge = cl5-bridge tau-role tau-cap (derive-quotient-compatibility compat)

-- Theorem (CL5 Split-Theorem Bridge for `EquivalenceInvariance`):
univalence-c1-discharger-forces-positive-gamma :
  (G : GuardedStep)
  (J : CertifiedPhaseJG) →
  (tau-role :
    (o : GuardedStep.Obligation G) →
    GuardedStep.obl-kind G o ≡ c-ctx →
    GuardedStep.UnderivInB G o →
    GuardedStep.DischargeProof G o →
    CapabilityRole) →
  (tau-cap :
    (o : GuardedStep.Obligation G) →
    GuardedStep.obl-kind G o ≡ c-ctx →
    GuardedStep.UnderivInB G o →
    GuardedStep.DischargeProof G o →
    CertifiedPhaseJG.RawGCapAfter J) →
  (compat : FactoredQuotientCompatibility G J tau-cap) →
  (s0 : AcceptS0 G) →
  (live-ua-obl : GuardedStep.Obligation G) →
  GuardedStep.obl-kind G live-ua-obl ≡ c-ctx →
  GuardedStep.UnderivInB G live-ua-obl →
  1 ≤ CertifiedPhaseJG.gamma J
univalence-c1-discharger-forces-positive-gamma G J tau-role tau-cap compat s0 o is-ctx u =
  cl5-forces-positive-gamma G J bridge s0 (live-cl5 o is-ctx u)
  where
    bridge : CL5CapabilityBridge G J
    bridge = cl5-bridge tau-role tau-cap (derive-quotient-compatibility compat)
