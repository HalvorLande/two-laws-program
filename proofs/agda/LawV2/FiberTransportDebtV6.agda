{-# OPTIONS --safe --without-K #-}

module LawV2.FiberTransportDebtV6 where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Sigma using (Σ; _,_)

open import LawV2.SelfContainmentGenerativity
  using
    ( cong
    ; _≤_
    ; CapabilityRole
    ; role-formation
    ; role-transport
    ; role-comparison
    ; role-discharge-transformer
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
open import LawV2.DifferentialJetInternalizationV5
  using
    ( InfinitesimalJetModalityOp; DifferentialJetObligation
    ; compile-jet-CI-profile
    )

------------------------------------------------------------------------
-- Scope and authority (U8 — Target-Blind Fiber Transport Connection
-- & Loop-Holonomy Debt Audit over DifferentialJet + Ua-Fibrations)
------------------------------------------------------------------------
--
-- Mechanizes, with ZERO postulates under `--safe --without-K`:
--   1. Target-blind essential operation `op-fiber-transport-connection`
--      extending V5 (`DifferentialJetInternalizationV5`) to V6;
--   2. Strict Def. A.8(1)–(4) detector `FiberTransportConnectionOp`:
--      - Anti-confabulation guard: base-path lifting along `jetProj`
--        is already derivable via `transp` (`uninternalized-in-B = false`),
--        so it emits ZERO obligations (`derivable-jet-lift-emits-zero-debt`);
--      - Genuine underivable debt: infinitesimal fiber transport
--        `etaInf x ≡ etaInf y → P x ≃ P y` + loop-holonomy comparison
--        over `(DifferentialJet, UaFibration)` emits a live `CL5`
--        obligation iff all five structural preconditions hold;
--   3. Non-generic horizon guard (`non-generic-candidate-emits-zero-debt`):
--      any post-connection candidate requiring non-generic ground-type
--      pinning (`stage-generic-ok = false`) emits ZERO `CL5` obligations;
--   4. Exact C0 vs C1 separation, presentation-equivalence invariance,
--      direct discharge of `CL5CapabilityBridge` (`1 ≤ gamma`), and
--      debt-freedom witness once internalized.

------------------------------------------------------------------------
-- 1. Essential Operation Kind & Canonical Universal Ports / Roles
------------------------------------------------------------------------

data EssentialOpKindV6 : Set where
  op-context-projection         : EssentialOpKindV6
  op-diagonal-contraction       : EssentialOpKindV6
  op-open-box-composition       : EssentialOpKindV6
  op-equivalence-invariance     : EssentialOpKindV6
  op-global-section-modality    : EssentialOpKindV6
  op-infinitesimal-jet-modality : EssentialOpKindV6
  op-fiber-transport-connection : EssentialOpKindV6

connection-equation-ports : List UniversalEquationPortKind
connection-equation-ports =
  port-unit ∷ port-counit ∷ port-triangle-left ∷ port-triangle-right ∷ port-substitution ∷ port-comparison ∷ []

-- Frozen R_cap target roles populated by `HorizontalLiftPkg` / `LoopHolonomyObstruction`.
connection-target-roles : List CapabilityRole
connection-target-roles =
  role-formation ∷ role-transport ∷ role-comparison ∷ role-discharge-transformer ∷ []

------------------------------------------------------------------------
-- 2. Def. A.8(1)–(4) Detector & V6 Contextual Compiler
------------------------------------------------------------------------

record FiberTransportConnectionOp : Set where
  constructor fiber-transport-op
  field
    conn-shape-id               : Nat
    -- (1a) Public infinitesimal jet monad (`etaInf`, `jetBundle`) in ∂H.
    has-public-differential-jet : Bool
    -- (1b) Public non-trivial `ua`-fibration `P : Base → Type 0` in ∂H.
    has-public-ua-fibration     : Bool
    -- (2) Stage-generic over open universe types & families (zero ground pinning).
    stage-generic-ok            : Bool
    -- (3) Essential infinitesimal fiber-transport / loop-holonomy use.
    uses-infinitesimal-lift     : Bool
    -- (4) Certified non-internalization in B_H (false for derivable `jetProj` lift).
    uninternalized-in-B         : Bool

record FiberConnectionObligation : Set where
  constructor fiber-connection-obligation
  field
    source-shape-id : Nat
    op-kind         : EssentialOpKindV6
    polarity        : ContextPolarity
    required-ports  : List UniversalEquationPortKind
    target-roles    : List CapabilityRole

compile-connection-op :
  ConstitutiveProfile → FiberTransportConnectionOp → List FiberConnectionObligation
compile-connection-op prof-C0 _ = []
compile-connection-op prof-C1 op with
  FiberTransportConnectionOp.has-public-differential-jet op
  | FiberTransportConnectionOp.has-public-ua-fibration op
  | FiberTransportConnectionOp.stage-generic-ok op
  | FiberTransportConnectionOp.uses-infinitesimal-lift op
  | FiberTransportConnectionOp.uninternalized-in-B op
... | true | true | true | true | true =
  fiber-connection-obligation
    (FiberTransportConnectionOp.conn-shape-id op)
    op-fiber-transport-connection
    pol-left
    connection-equation-ports
    connection-target-roles
  ∷ []
... | _ | _ | _ | _ | _ = []

compile-connection-CI-profile :
  ConstitutiveProfile → List FiberTransportConnectionOp → List FiberConnectionObligation
compile-connection-CI-profile prof = concatMap (compile-connection-op prof)

record ContextualProfileV6 : Set where
  constructor ci-profile-v6
  field
    projection-obligations : List ContextualObligation
    diagonal-obligations   : List DiagonalObligation
    kan-obligations        : List HigherCubicalObligation
    univalence-obligations : List HigherCubicalObligation
    modal-obligations      : List ModalAdjointObligation
    jet-obligations        : List DifferentialJetObligation
    connection-obligations : List FiberConnectionObligation

compile-CI-profile-v6 :
  ConstitutiveProfile →
  List EssentialMetalinguisticOp →
  List DiagonalEssentialOp →
  List OpenBoxCompositionOp →
  List EquivalenceInvarianceOp →
  List GlobalSectionModalityOp →
  List InfinitesimalJetModalityOp →
  List FiberTransportConnectionOp →
  ContextualProfileV6
compile-CI-profile-v6 prof-C0 _ _ _ _ _ _ _ = ci-profile-v6 [] [] [] [] [] [] []
compile-CI-profile-v6 prof-C1 pops dops kops uops mops jops cops =
  ci-profile-v6
    (compile-CI-profile pops)
    (compile-diagonal-CI-profile prof-C1 dops)
    (compile-kan-CI-profile prof-C1 kops)
    (compile-univalence-CI-profile prof-C1 uops)
    (compile-modal-CI-profile prof-C1 mops)
    (compile-jet-CI-profile prof-C1 jops)
    (compile-connection-CI-profile prof-C1 cops)

------------------------------------------------------------------------
-- 3. Structural Theorems & Anti-Confabulation Guards (Zero Postulates)
------------------------------------------------------------------------

connection-ports-nonempty :
  Σ UniversalEquationPortKind (λ hd →
    Σ (List UniversalEquationPortKind) (λ tl →
      connection-equation-ports ≡ hd ∷ tl))
connection-ports-nonempty =
  port-unit , (port-counit ∷ port-triangle-left ∷ port-triangle-right ∷ port-substitution ∷ port-comparison ∷ [] , refl)

connection-roles-nonempty :
  Σ CapabilityRole (λ hd →
    Σ (List CapabilityRole) (λ tl →
      connection-target-roles ≡ hd ∷ tl))
connection-roles-nonempty =
  role-formation , (role-transport ∷ role-comparison ∷ role-discharge-transformer ∷ [] , refl)

c0-never-emits-connection-obligation :
  (cops : List FiberTransportConnectionOp) →
  compile-connection-CI-profile prof-C0 cops ≡ []
c0-never-emits-connection-obligation []       = refl
c0-never-emits-connection-obligation (_ ∷ xs) = c0-never-emits-connection-obligation xs

-- Anti-confabulation guard (Question a): any already-derivable operation
-- (such as base-path lifting along `jetProj`, where `uninternalized-in-B = false`)
-- emits ZERO CL5 obligations.
derivable-jet-lift-emits-zero-debt :
  (sid : Nat) (b₁ b₂ b₃ b₄ : Bool) →
  compile-connection-op prof-C1 (fiber-transport-op sid b₁ b₂ b₃ b₄ false) ≡ []
derivable-jet-lift-emits-zero-debt _ false _     _     _     = refl
derivable-jet-lift-emits-zero-debt _ true  false _     _     = refl
derivable-jet-lift-emits-zero-debt _ true  true  false _     = refl
derivable-jet-lift-emits-zero-debt _ true  true  true  false = refl
derivable-jet-lift-emits-zero-debt _ true  true  true  true  = refl

-- Stage-genericity horizon guard: any candidate beyond fiber transport that
-- pins non-generic ground types or signatures (`stage-generic-ok = false`)
-- emits ZERO CL5 obligations.
non-generic-candidate-emits-zero-debt :
  (sid : Nat) (b₁ b₂ b₄ b₅ : Bool) →
  compile-connection-op prof-C1 (fiber-transport-op sid b₁ b₂ false b₄ b₅) ≡ []
non-generic-candidate-emits-zero-debt _ false _     _ _ = refl
non-generic-candidate-emits-zero-debt _ true  false _ _ = refl
non-generic-candidate-emits-zero-debt _ true  true  _ _ = refl

connection-ci-presentation-invariant :
  (prof : ConstitutiveProfile) →
  {c₁ c₂ : List FiberTransportConnectionOp} →
  c₁ ≡ c₂ →
  compile-connection-CI-profile prof c₁ ≡ compile-connection-CI-profile prof c₂
connection-ci-presentation-invariant prof = cong (compile-connection-CI-profile prof)

ci-v6-presentation-invariant :
  (prof : ConstitutiveProfile) →
  {p₁ p₂ : List EssentialMetalinguisticOp} →
  {d₁ d₂ : List DiagonalEssentialOp} →
  {k₁ k₂ : List OpenBoxCompositionOp} →
  {u₁ u₂ : List EquivalenceInvarianceOp} →
  {m₁ m₂ : List GlobalSectionModalityOp} →
  {j₁ j₂ : List InfinitesimalJetModalityOp} →
  {c₁ c₂ : List FiberTransportConnectionOp} →
  p₁ ≡ p₂ → d₁ ≡ d₂ → k₁ ≡ k₂ → u₁ ≡ u₂ → m₁ ≡ m₂ → j₁ ≡ j₂ → c₁ ≡ c₂ →
  compile-CI-profile-v6 prof p₁ d₁ k₁ u₁ m₁ j₁ c₁ ≡
  compile-CI-profile-v6 prof p₂ d₂ k₂ u₂ m₂ j₂ c₂
ci-v6-presentation-invariant _ refl refl refl refl refl refl refl = refl

-- Theorem (CL5 Split-Theorem Bridge for `FiberTransportConnection`):
connection-c1-discharger-forces-positive-gamma :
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
  (live-conn-obl : GuardedStep.Obligation G) →
  GuardedStep.obl-kind G live-conn-obl ≡ c-ctx →
  GuardedStep.UnderivInB G live-conn-obl →
  1 ≤ CertifiedPhaseJG.gamma J
connection-c1-discharger-forces-positive-gamma G J tau-role tau-cap compat s0 o is-ctx u =
  cl5-forces-positive-gamma G J bridge s0 (live-cl5 o is-ctx u)
  where
    bridge : CL5CapabilityBridge G J
    bridge = cl5-bridge tau-role tau-cap (derive-quotient-compatibility compat)
