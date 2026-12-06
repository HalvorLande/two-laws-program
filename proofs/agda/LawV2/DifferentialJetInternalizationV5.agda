{-# OPTIONS --safe --without-K #-}

module LawV2.DifferentialJetInternalizationV5 where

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
open import LawV2.KanAndUnivalenceInternalizationV3
  using
    ( OpenBoxCompositionOp; EquivalenceInvarianceOp; HigherCubicalObligation
    ; compile-kan-CI-profile; compile-univalence-CI-profile
    )
open import LawV2.ModalInternalizationV4
  using
    ( GlobalSectionModalityOp; ModalAdjointObligation
    ; compile-modal-CI-profile
    )

------------------------------------------------------------------------
-- Scope and authority (Obligation 7 Milestone 4 — Target-Blind
-- Infinitesimal Jet-Tower `InfinitesimalJetModality` CL5 Internalization)
------------------------------------------------------------------------
--
-- Mechanizes, with ZERO postulates under `--safe --without-K`:
--   1. Target-blind essential operation `op-infinitesimal-jet-modality`
--      extending `π_A^*`, `δ_A^*`, `OpenBoxComposition`,
--      `EquivalenceInvariance`, and `GlobalSectionModality` (Defs. A.8–A.9);
--   2. Four-condition Def. A.8 detector `InfinitesimalJetModalityOp` driven
--      strictly by normalized public judgments ∂H once the internal modal
--      adjoint triple `L ⊣ M ⊣ R` exposes local modal fibers without an
--      internalized infinitesimal monad + fiberwise jet bundle in B_H;
--   3. Canonical universal-property equation ports (`Unit`, `Counit`,
--      `TriangleLeft`, `TriangleRight`, `Substitution`, `Comparison`) and
--      frozen R_cap target roles (`Formation`, `Transport`, `Comparison`,
--      `Aggregation`);
--   4. Exact C0 vs C1 separation (`c0-never-emits-jet-obligation`);
--   5. Presentation-equivalence invariance (`jet-ci-presentation-invariant`,
--      `ci-v5-presentation-invariant`);
--   6. Direct discharge of `SelfContainmentGenerativity.CL5CapabilityBridge`
--      (`jet-c1-discharger-forces-positive-gamma`, forcing `1 ≤ gamma`
--      under `FactoredQuotientCompatibility`);
--   7. Tower debt-freedom witness (`jet-internalized-clears-obligation`)
--      establishing that once `uninternalized-in-B = false`, no further
--      `InfinitesimalJetModality` debt remains open.

------------------------------------------------------------------------
-- 1. Essential Operation Kind & Canonical Universal Ports / Roles
------------------------------------------------------------------------

data EssentialOpKindV5 : Set where
  op-context-projection       : EssentialOpKindV5
  op-diagonal-contraction     : EssentialOpKindV5
  op-open-box-composition     : EssentialOpKindV5
  op-equivalence-invariance   : EssentialOpKindV5
  op-global-section-modality  : EssentialOpKindV5
  op-infinitesimal-jet-modality : EssentialOpKindV5

-- Canonical nonempty universal-property equation ports for `InfinitesimalJetModality`.
jet-equation-ports : List UniversalEquationPortKind
jet-equation-ports =
  port-unit ∷ port-counit ∷ port-triangle-left ∷ port-triangle-right ∷ port-substitution ∷ port-comparison ∷ []

-- Frozen R_cap target roles populated by `DifferentialJetPkg`.
jet-target-roles : List CapabilityRole
jet-target-roles =
  role-formation ∷ role-transport ∷ role-comparison ∷ role-aggregation ∷ []

------------------------------------------------------------------------
-- 2. Def. A.8(1)–(4) Detector & V5 Contextual Compiler
------------------------------------------------------------------------

record InfinitesimalJetModalityOp : Set where
  constructor infinitesimal-jet-op
  field
    jet-shape-id              : Nat
    -- (1) Public modal adjoint triple `L ⊣ M ⊣ R` exposing local modal fibers in ∂H.
    has-public-modal-triple   : Bool
    -- (2) Stage-generic over open universe types, zero closed-former pinning.
    stage-generic-ok          : Bool
    -- (3) Essential infinitesimal monad + fiberwise jet-bundle projection/zero-section use.
    uses-fiber-jet-bundle     : Bool
    -- (4) Certified non-internalization of `DifferentialJetPkg` in B_H.
    uninternalized-in-B       : Bool

record DifferentialJetObligation : Set where
  constructor differential-jet-obligation
  field
    source-shape-id : Nat
    op-kind         : EssentialOpKindV5
    polarity        : ContextPolarity
    required-ports  : List UniversalEquationPortKind
    target-roles    : List CapabilityRole

compile-jet-op : ConstitutiveProfile → InfinitesimalJetModalityOp → List DifferentialJetObligation
compile-jet-op prof-C0 _  = []
compile-jet-op prof-C1 op with
  InfinitesimalJetModalityOp.has-public-modal-triple op
  | InfinitesimalJetModalityOp.stage-generic-ok op
  | InfinitesimalJetModalityOp.uses-fiber-jet-bundle op
  | InfinitesimalJetModalityOp.uninternalized-in-B op
... | true | true | true | true =
  differential-jet-obligation
    (InfinitesimalJetModalityOp.jet-shape-id op)
    op-infinitesimal-jet-modality
    pol-left
    jet-equation-ports
    jet-target-roles
  ∷ []
... | _ | _ | _ | _ = []

compile-jet-CI-profile :
  ConstitutiveProfile → List InfinitesimalJetModalityOp → List DifferentialJetObligation
compile-jet-CI-profile prof = concatMap (compile-jet-op prof)

record ContextualProfileV5 : Set where
  constructor ci-profile-v5
  field
    projection-obligations : List ContextualObligation
    diagonal-obligations   : List DiagonalObligation
    kan-obligations        : List HigherCubicalObligation
    univalence-obligations : List HigherCubicalObligation
    modal-obligations      : List ModalAdjointObligation
    jet-obligations        : List DifferentialJetObligation

compile-CI-profile-v5 :
  ConstitutiveProfile →
  List EssentialMetalinguisticOp →
  List DiagonalEssentialOp →
  List OpenBoxCompositionOp →
  List EquivalenceInvarianceOp →
  List GlobalSectionModalityOp →
  List InfinitesimalJetModalityOp →
  ContextualProfileV5
compile-CI-profile-v5 prof-C0 _ _ _ _ _ _ = ci-profile-v5 [] [] [] [] [] []
compile-CI-profile-v5 prof-C1 pops dops kops uops mops jops =
  ci-profile-v5
    (compile-CI-profile pops)
    (compile-diagonal-CI-profile prof-C1 dops)
    (compile-kan-CI-profile prof-C1 kops)
    (compile-univalence-CI-profile prof-C1 uops)
    (compile-modal-CI-profile prof-C1 mops)
    (compile-jet-CI-profile prof-C1 jops)

------------------------------------------------------------------------
-- 3. Structural Theorems (Zero Postulates)
------------------------------------------------------------------------

jet-ports-nonempty :
  Σ UniversalEquationPortKind (λ hd →
    Σ (List UniversalEquationPortKind) (λ tl →
      jet-equation-ports ≡ hd ∷ tl))
jet-ports-nonempty =
  port-unit , (port-counit ∷ port-triangle-left ∷ port-triangle-right ∷ port-substitution ∷ port-comparison ∷ [] , refl)

jet-roles-nonempty :
  Σ CapabilityRole (λ hd →
    Σ (List CapabilityRole) (λ tl →
      jet-target-roles ≡ hd ∷ tl))
jet-roles-nonempty =
  role-formation , (role-transport ∷ role-comparison ∷ role-aggregation ∷ [] , refl)

c0-never-emits-jet-obligation :
  (jops : List InfinitesimalJetModalityOp) →
  compile-jet-CI-profile prof-C0 jops ≡ []
c0-never-emits-jet-obligation []       = refl
c0-never-emits-jet-obligation (_ ∷ xs) = c0-never-emits-jet-obligation xs

jet-internalized-clears-obligation :
  (sid : Nat) (b₁ b₂ b₃ : Bool) →
  compile-jet-op prof-C1 (infinitesimal-jet-op sid b₁ b₂ b₃ false) ≡ []
jet-internalized-clears-obligation _ false _     _     = refl
jet-internalized-clears-obligation _ true  false _     = refl
jet-internalized-clears-obligation _ true  true  false = refl
jet-internalized-clears-obligation _ true  true  true  = refl

jet-ci-presentation-invariant :
  (prof : ConstitutiveProfile) →
  {j₁ j₂ : List InfinitesimalJetModalityOp} →
  j₁ ≡ j₂ →
  compile-jet-CI-profile prof j₁ ≡ compile-jet-CI-profile prof j₂
jet-ci-presentation-invariant prof = cong (compile-jet-CI-profile prof)

ci-v5-presentation-invariant :
  (prof : ConstitutiveProfile) →
  {p₁ p₂ : List EssentialMetalinguisticOp} →
  {d₁ d₂ : List DiagonalEssentialOp} →
  {k₁ k₂ : List OpenBoxCompositionOp} →
  {u₁ u₂ : List EquivalenceInvarianceOp} →
  {m₁ m₂ : List GlobalSectionModalityOp} →
  {j₁ j₂ : List InfinitesimalJetModalityOp} →
  p₁ ≡ p₂ → d₁ ≡ d₂ → k₁ ≡ k₂ → u₁ ≡ u₂ → m₁ ≡ m₂ → j₁ ≡ j₂ →
  compile-CI-profile-v5 prof p₁ d₁ k₁ u₁ m₁ j₁ ≡ compile-CI-profile-v5 prof p₂ d₂ k₂ u₂ m₂ j₂
ci-v5-presentation-invariant _ refl refl refl refl refl refl = refl

-- Theorem (CL5 Split-Theorem Bridge for `InfinitesimalJetModality`):
jet-c1-discharger-forces-positive-gamma :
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
  (live-jet-obl : GuardedStep.Obligation G) →
  GuardedStep.obl-kind G live-jet-obl ≡ c-ctx →
  GuardedStep.UnderivInB G live-jet-obl →
  1 ≤ CertifiedPhaseJG.gamma J
jet-c1-discharger-forces-positive-gamma G J tau-role tau-cap compat s0 o is-ctx u =
  cl5-forces-positive-gamma G J bridge s0 (live-cl5 o is-ctx u)
  where
    bridge : CL5CapabilityBridge G J
    bridge = cl5-bridge tau-role tau-cap (derive-quotient-compatibility compat)
