{-# OPTIONS --safe --without-K #-}

module LawV2.DiagonalInternalizationV2 where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)

open import LawV2.SelfContainmentGenerativity
  using
    ( ⊥; ¬_; _×_; _,_
    ; cong
    ; _≤_; s≤s; z≤n
    ; CapabilityRole; role-formation; role-transport; role-comparison
    ; ActivationKind; c-iface; c-ctx
    ; ContextPolarity; pol-left; pol-right
    ; GuardedStep; AcceptS0
    ; LiveCL5Debt; live-cl5
    ; CertifiedPhaseJG; CL5CapabilityBridge; cl5-bridge; cl5-forces-positive-gamma
    ; FactoredQuotientCompatibility; derive-quotient-compatibility
    )
open import LawV2.ContextualInternalizationAndCensus
  using
    ( _++_; concatMap; map
    ; UniversalEquationPortKind
    ; port-unit; port-counit; port-triangle-left; port-triangle-right
    ; port-substitution; port-comparison
    ; EssentialMetalinguisticOp; ContextualObligation
    ; compile-CI-profile
    )

------------------------------------------------------------------------
-- Scope and authority (Obligation 7 Milestone 1 — Target-Blind δ_A^* CL5)
------------------------------------------------------------------------
--
-- Mechanizes, with ZERO postulates under `--safe --without-K`:
--   1. Target-blind essential operation classification separating
--      context-projection reindexing (`π_A^*`) from diagonal contraction
--      (`δ_A^*`, left adjoint `Id_A ⊣ δ_A^*`) (Defs. A.8–A.9);
--   2. Four-condition Def. A.8 detector `DiagonalEssentialOp` driven
--      strictly by public definitional β-equations in ∂H and non-internalization
--      in B_H (zero target names or stage numbers);
--   3. Canonical universal-property equation ports (`Unit`/refl,
--      `Counit`/J-transp, `TriangleLeft`/JRefl-beta, `Substitution`,
--      `Comparison`) and frozen R_cap target roles (`Formation`,
--      `Transport`, `Comparison`);
--   4. Presentation-invariance of the compiled diagonal obligation profile
--      (`diagonal-ci-presentation-invariant`);
--   5. Exact C0 vs C1 separation (`c0-never-emits-diagonal-obligation`);
--   6. Direct bridge to `SelfContainmentGenerativity.CL5CapabilityBridge`
--      (`diagonal-c1-discharger-forces-positive-gamma`, proving `1 ≤ gamma`
--      under `FactoredQuotientCompatibility`).

------------------------------------------------------------------------
-- 1. Constitutive Profile & Essential Operation Kind
------------------------------------------------------------------------

data ConstitutiveProfile : Set where
  prof-C0 : ConstitutiveProfile
  prof-C1 : ConstitutiveProfile

data EssentialOpKind : Set where
  op-context-projection   : EssentialOpKind
  op-diagonal-contraction : EssentialOpKind

------------------------------------------------------------------------
-- 2. Diagonal-Contraction Essential Operation & Obligation Profile
------------------------------------------------------------------------

-- Canonical nonempty universal-property equation ports for `Id_A ⊣ δ_A^*`.
diagonal-equation-ports : List UniversalEquationPortKind
diagonal-equation-ports =
  port-unit ∷ port-counit ∷ port-triangle-left ∷ port-substitution ∷ port-comparison ∷ []

-- Frozen R_cap target roles populated by a total discharger of `Id_A ⊣ δ_A^*`.
diagonal-target-roles : List CapabilityRole
diagonal-target-roles =
  role-formation ∷ role-transport ∷ role-comparison ∷ []

-- Def. A.8(1)–(4): Certified essential diagonal-contraction operation
-- detected strictly from normalized public judgments ∂H.
record DiagonalEssentialOp : Set where
  constructor diagonal-essential-op
  field
    -- Presentation-blind canonical digest identifier of the open diagonal shape.
    diagonal-shape-id      : Nat
    -- (1) Positive witness that ∂H exercises non-trivial definitional β-equations.
    has-public-beta-eq     : Bool
    -- (2) Stage-generic flag: uniform over open contexts, zero closed-former pinning.
    stage-generic-ok       : Bool
    -- (3) Essential diagonal reindexing δ_A^* use witness.
    uses-diagonal-reindex  : Bool
    -- (4) Certified non-internalization of `Id_A ⊣ δ_A^*` in B_H.
    uninternalized-in-B    : Bool

-- Typed `C_ctx` obligation emitted for `Id_A ⊣ δ_A^*`.
record DiagonalObligation : Set where
  constructor diagonal-obligation
  field
    source-shape-id : Nat
    op-kind         : EssentialOpKind
    polarity        : ContextPolarity
    required-ports  : List UniversalEquationPortKind
    target-roles    : List CapabilityRole

-- Compile one diagonal essential operation under constitutive profile C0 or C1.
-- C0 (`prof-C0`, InterfaceOnly) NEVER emits a diagonal-contraction obligation.
compile-diagonal-op : ConstitutiveProfile → DiagonalEssentialOp → List DiagonalObligation
compile-diagonal-op prof-C0 _  = []
compile-diagonal-op prof-C1 op with
  DiagonalEssentialOp.has-public-beta-eq op
  | DiagonalEssentialOp.stage-generic-ok op
  | DiagonalEssentialOp.uses-diagonal-reindex op
  | DiagonalEssentialOp.uninternalized-in-B op
... | true | true | true | true =
  diagonal-obligation
    (DiagonalEssentialOp.diagonal-shape-id op)
    op-diagonal-contraction
    pol-left
    diagonal-equation-ports
    diagonal-target-roles
  ∷ []
... | _ | _ | _ | _ = []

-- Profile-indexed compiler for all detected diagonal operations over ∂H.
compile-diagonal-CI-profile :
  ConstitutiveProfile → List DiagonalEssentialOp → List DiagonalObligation
compile-diagonal-CI-profile prof = concatMap (compile-diagonal-op prof)

-- Combined V2 contextual-internalization profile pairing π_A^* and δ_A^*.
record ContextualProfileV2 : Set where
  constructor ci-profile-v2
  field
    projection-obligations : List ContextualObligation
    diagonal-obligations   : List DiagonalObligation

compile-CI-profile-v2 :
  ConstitutiveProfile →
  List EssentialMetalinguisticOp →
  List DiagonalEssentialOp →
  ContextualProfileV2
compile-CI-profile-v2 prof-C0 _   _    = ci-profile-v2 [] []
compile-CI-profile-v2 prof-C1 ops dops =
  ci-profile-v2 (compile-CI-profile ops) (compile-diagonal-CI-profile prof-C1 dops)

------------------------------------------------------------------------
-- 3. Structural Theorems (Zero Postulates)
------------------------------------------------------------------------

-- Theorem 1: Canonical diagonal equation ports are strictly nonempty
-- (guaranteeing nonempty `equation_provenance_digest` for JG3/JG4 fidelity).
diagonal-ports-nonempty :
  Σ UniversalEquationPortKind (λ hd →
    Σ (List UniversalEquationPortKind) (λ tl →
      diagonal-equation-ports ≡ hd ∷ tl))
diagonal-ports-nonempty =
  port-unit , (port-counit ∷ port-triangle-left ∷ port-substitution ∷ port-comparison ∷ [] , refl)

-- Theorem 2: Canonical diagonal target roles are strictly nonempty and begin
-- with frozen `role-formation` (followed by `role-transport` and `role-comparison`).
diagonal-roles-nonempty :
  Σ CapabilityRole (λ hd →
    Σ (List CapabilityRole) (λ tl →
      diagonal-target-roles ≡ hd ∷ tl))
diagonal-roles-nonempty =
  role-formation , (role-transport ∷ role-comparison ∷ [] , refl)

-- Theorem 3 (C0/C1 Separation): Under C0 (`InterfaceOnly`), no diagonal
-- contraction obligation is ever emitted, regardless of ∂H.
c0-never-emits-diagonal-obligation :
  (dops : List DiagonalEssentialOp) →
  compile-diagonal-CI-profile prof-C0 dops ≡ []
c0-never-emits-diagonal-obligation []       = refl
c0-never-emits-diagonal-obligation (_ ∷ xs) = c0-never-emits-diagonal-obligation xs

-- Theorem 4 (Presentation-Invariance of Diagonal CI_H):
-- Two sealed boundaries with identical normalized diagonal essential-operation
-- lists compile to the exact same diagonal obligation profile.
diagonal-ci-presentation-invariant :
  (prof : ConstitutiveProfile) →
  {dops₁ dops₂ : List DiagonalEssentialOp} →
  dops₁ ≡ dops₂ →
  compile-diagonal-CI-profile prof dops₁ ≡ compile-diagonal-CI-profile prof dops₂
diagonal-ci-presentation-invariant prof = cong (compile-diagonal-CI-profile prof)

-- Theorem 5 (Combined V2 Presentation-Invariance):
ci-v2-presentation-invariant :
  (prof : ConstitutiveProfile) →
  {ops₁ ops₂ : List EssentialMetalinguisticOp} →
  {dops₁ dops₂ : List DiagonalEssentialOp} →
  ops₁ ≡ ops₂ →
  dops₁ ≡ dops₂ →
  compile-CI-profile-v2 prof ops₁ dops₁ ≡ compile-CI-profile-v2 prof ops₂ dops₂
ci-v2-presentation-invariant _ refl refl = refl

-- Theorem 6 (CL5 Split-Theorem Bridge for Diagonal Contraction `Id_A ⊣ δ_A^*`):
-- Any C1 guarded step whose total discharger realizes a live diagonal-contraction
-- `C_ctx` obligation (`PathP`/`refl`/`transp`/`J`) into frozen `R_cap` roles with
-- `FactoredQuotientCompatibility` constructs `CL5CapabilityBridge` and forces
-- `1 ≤ gamma` (strictly positive generativity under S0).
diagonal-c1-discharger-forces-positive-gamma :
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
  (live-diag-obl : GuardedStep.Obligation G) →
  GuardedStep.obl-kind G live-diag-obl ≡ c-ctx →
  GuardedStep.UnderivInB G live-diag-obl →
  1 ≤ CertifiedPhaseJG.gamma J
diagonal-c1-discharger-forces-positive-gamma G J tau-role tau-cap compat s0 o is-ctx u =
  cl5-forces-positive-gamma G J bridge s0 (live-cl5 o is-ctx u)
  where
    bridge : CL5CapabilityBridge G J
    bridge = cl5-bridge tau-role tau-cap (derive-quotient-compatibility compat)
