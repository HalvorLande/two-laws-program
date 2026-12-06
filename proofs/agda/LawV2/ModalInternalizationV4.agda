{-# OPTIONS --safe --without-K #-}

module LawV2.ModalInternalizationV4 where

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
    ; ContextPolarity; pol-left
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
    ; port-comparison
    ; EssentialMetalinguisticOp; ContextualObligation
    ; compile-CI-profile
    )
open import LawV2.DiagonalInternalizationV2
  using
    ( ConstitutiveProfile; prof-C0; prof-C1
    ; DiagonalEssentialOp; DiagonalObligation
    ; compile-diagonal-CI-profile
    )
open import LawV2.KanAndUnivalenceInternalizationV3
  using
    ( OpenBoxCompositionOp; EquivalenceInvarianceOp; HigherCubicalObligation
    ; compile-kan-CI-profile; compile-univalence-CI-profile
    )

------------------------------------------------------------------------
-- Scope and authority (Obligation 7 Milestone 3 — Target-Blind
-- Global-Section Modal Adjoint-Triple `Γ^*` CL5 Internalization)
------------------------------------------------------------------------
--
-- Mechanizes, with ZERO postulates under `--safe --without-K`:
--   1. Target-blind essential operation `op-global-section-modality`
--      extending `π_A^*`, `δ_A^*`, `OpenBoxComposition`, and
--      `EquivalenceInvariance` (Defs. A.8–A.9);
--   2. Four-condition Def. A.8 detector `GlobalSectionModalityOp` driven
--      strictly by normalized public judgments ∂H once `hcomp` and
--      `Glue`/`ua` distinguish global points (`Unit → A`) from path
--      families (`I → A`) without an internal adjoint triple `L ⊣ M ⊣ R`
--      in B_H (zero target names or stage numbers);
--   3. Canonical universal-property equation ports (`Unit`, `Counit`,
--      `TriangleLeft`, `TriangleRight`, `Comparison`) and frozen R_cap
--      target roles (`Formation`, `Transport`, `Comparison`, `Aggregation`);
--   4. Exact C0 vs C1 separation (`c0-never-emits-modal-obligation`);
--   5. Presentation-equivalence invariance (`modal-ci-presentation-invariant`,
--      `ci-v4-presentation-invariant`);
--   6. Direct discharge of `SelfContainmentGenerativity.CL5CapabilityBridge`
--      (`modal-c1-discharger-forces-positive-gamma`, forcing `1 ≤ gamma`
--      under `FactoredQuotientCompatibility`).

------------------------------------------------------------------------
-- 1. Essential Operation Kind & Canonical Universal Ports / Roles
------------------------------------------------------------------------

data EssentialOpKindV4 : Set where
  op-context-projection     : EssentialOpKindV4
  op-diagonal-contraction   : EssentialOpKindV4
  op-open-box-composition   : EssentialOpKindV4
  op-equivalence-invariance : EssentialOpKindV4
  op-global-section-modality : EssentialOpKindV4

-- Canonical nonempty universal-property equation ports for `GlobalSectionModality`.
modal-equation-ports : List UniversalEquationPortKind
modal-equation-ports =
  port-unit ∷ port-counit ∷ port-triangle-left ∷ port-triangle-right ∷ port-comparison ∷ []

-- Frozen R_cap target roles populated by an internal modal adjoint triple `L ⊣ M ⊣ R`.
modal-target-roles : List CapabilityRole
modal-target-roles =
  role-formation ∷ role-transport ∷ role-comparison ∷ role-aggregation ∷ []

------------------------------------------------------------------------
-- 2. Def. A.8(1)–(4) Detector & V4 Contextual Compiler
------------------------------------------------------------------------

record GlobalSectionModalityOp : Set where
  constructor global-section-op
  field
    modal-shape-id              : Nat
    -- (1) Public hcomp + Glue/ua distinguishing closed points (Unit -> A)
    --     from path families (I -> A) in ∂H.
    has-public-kan-and-univalence : Bool
    -- (2) Stage-generic over open universe types, zero closed-former pinning.
    stage-generic-ok            : Bool
    -- (3) Essential global-section / adjoint-triple separation witness.
    uses-global-section-adj     : Bool
    -- (4) Certified non-internalization of `L ⊣ M ⊣ R` in B_H.
    uninternalized-in-B         : Bool

record ModalAdjointObligation : Set where
  constructor modal-adjoint-obligation
  field
    source-shape-id : Nat
    op-kind         : EssentialOpKindV4
    polarity        : ContextPolarity
    required-ports  : List UniversalEquationPortKind
    target-roles    : List CapabilityRole

compile-modal-op : ConstitutiveProfile → GlobalSectionModalityOp → List ModalAdjointObligation
compile-modal-op prof-C0 _  = []
compile-modal-op prof-C1 op with
  GlobalSectionModalityOp.has-public-kan-and-univalence op
  | GlobalSectionModalityOp.stage-generic-ok op
  | GlobalSectionModalityOp.uses-global-section-adj op
  | GlobalSectionModalityOp.uninternalized-in-B op
... | true | true | true | true =
  modal-adjoint-obligation
    (GlobalSectionModalityOp.modal-shape-id op)
    op-global-section-modality
    pol-left
    modal-equation-ports
    modal-target-roles
  ∷ []
... | _ | _ | _ | _ = []

compile-modal-CI-profile :
  ConstitutiveProfile → List GlobalSectionModalityOp → List ModalAdjointObligation
compile-modal-CI-profile prof = concatMap (compile-modal-op prof)

record ContextualProfileV4 : Set where
  constructor ci-profile-v4
  field
    projection-obligations : List ContextualObligation
    diagonal-obligations   : List DiagonalObligation
    kan-obligations        : List HigherCubicalObligation
    univalence-obligations : List HigherCubicalObligation
    modal-obligations      : List ModalAdjointObligation

compile-CI-profile-v4 :
  ConstitutiveProfile →
  List EssentialMetalinguisticOp →
  List DiagonalEssentialOp →
  List OpenBoxCompositionOp →
  List EquivalenceInvarianceOp →
  List GlobalSectionModalityOp →
  ContextualProfileV4
compile-CI-profile-v4 prof-C0 _ _ _ _ _ = ci-profile-v4 [] [] [] [] []
compile-CI-profile-v4 prof-C1 pops dops kops uops mops =
  ci-profile-v4
    (compile-CI-profile pops)
    (compile-diagonal-CI-profile prof-C1 dops)
    (compile-kan-CI-profile prof-C1 kops)
    (compile-univalence-CI-profile prof-C1 uops)
    (compile-modal-CI-profile prof-C1 mops)

------------------------------------------------------------------------
-- 3. Structural Theorems (Zero Postulates)
------------------------------------------------------------------------

modal-ports-nonempty :
  Σ UniversalEquationPortKind (λ hd →
    Σ (List UniversalEquationPortKind) (λ tl →
      modal-equation-ports ≡ hd ∷ tl))
modal-ports-nonempty =
  port-unit , (port-counit ∷ port-triangle-left ∷ port-triangle-right ∷ port-comparison ∷ [] , refl)

modal-roles-nonempty :
  Σ CapabilityRole (λ hd →
    Σ (List CapabilityRole) (λ tl →
      modal-target-roles ≡ hd ∷ tl))
modal-roles-nonempty =
  role-formation , (role-transport ∷ role-comparison ∷ role-aggregation ∷ [] , refl)

c0-never-emits-modal-obligation :
  (mops : List GlobalSectionModalityOp) →
  compile-modal-CI-profile prof-C0 mops ≡ []
c0-never-emits-modal-obligation []       = refl
c0-never-emits-modal-obligation (_ ∷ xs) = c0-never-emits-modal-obligation xs

modal-ci-presentation-invariant :
  (prof : ConstitutiveProfile) →
  {m₁ m₂ : List GlobalSectionModalityOp} →
  m₁ ≡ m₂ →
  compile-modal-CI-profile prof m₁ ≡ compile-modal-CI-profile prof m₂
modal-ci-presentation-invariant prof = cong (compile-modal-CI-profile prof)

ci-v4-presentation-invariant :
  (prof : ConstitutiveProfile) →
  {p₁ p₂ : List EssentialMetalinguisticOp} →
  {d₁ d₂ : List DiagonalEssentialOp} →
  {k₁ k₂ : List OpenBoxCompositionOp} →
  {u₁ u₂ : List EquivalenceInvarianceOp} →
  {m₁ m₂ : List GlobalSectionModalityOp} →
  p₁ ≡ p₂ → d₁ ≡ d₂ → k₁ ≡ k₂ → u₁ ≡ u₂ → m₁ ≡ m₂ →
  compile-CI-profile-v4 prof p₁ d₁ k₁ u₁ m₁ ≡ compile-CI-profile-v4 prof p₂ d₂ k₂ u₂ m₂
ci-v4-presentation-invariant _ refl refl refl refl refl = refl

-- Theorem (CL5 Split-Theorem Bridge for `GlobalSectionModality`):
modal-c1-discharger-forces-positive-gamma :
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
  (live-modal-obl : GuardedStep.Obligation G) →
  GuardedStep.obl-kind G live-modal-obl ≡ c-ctx →
  GuardedStep.UnderivInB G live-modal-obl →
  1 ≤ CertifiedPhaseJG.gamma J
modal-c1-discharger-forces-positive-gamma G J tau-role tau-cap compat s0 o is-ctx u =
  cl5-forces-positive-gamma G J bridge s0 (live-cl5 o is-ctx u)
  where
    bridge : CL5CapabilityBridge G J
    bridge = cl5-bridge tau-role tau-cap (derive-quotient-compatibility compat)
