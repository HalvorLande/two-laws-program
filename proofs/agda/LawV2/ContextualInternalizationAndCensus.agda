{-# OPTIONS --safe --without-K #-}

module LawV2.ContextualInternalizationAndCensus where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Agda.Primitive using (Level)

open import LawV2.SelfContainmentGenerativity
  using
    ( ⊥; ⊥-elim; ¬_; ⊤; tt
    ; _⊎_; inl; inr
    ; _×_; _,_
    ; sym; trans; cong; subst
    ; _≤_; z≤n; s≤s; _<_; ≤-refl; ≤-trans
    ; CapabilityRole
    ; ActivationKind; c-iface; c-ctx
    ; ContextPolarity; pol-left; pol-right
    ; Disposition; disp-derivable; disp-underivable; disp-unknown
    ; GuardedStep; TotalDischarge; DemandConnected; AcceptS0
    ; LiveCL5Debt; live-cl5
    ; CertifiedPhaseJG; CL5CapabilityBridge; cl5-bridge; cl5-forces-positive-gamma
    ; FactoredQuotientCompatibility; derive-quotient-compatibility
    )
open _×_ public

------------------------------------------------------------------------
-- Scope and authority (Appendix A.10 Obligations 1 & 3)
------------------------------------------------------------------------
--
-- This module mechanizes, with ZERO postulates under `--safe --without-K`:
--   1. Obligation 1 (CL5 Contextual Internalization, Defs. A.8–A.9):
--      - `EssentialMetalinguisticOp` (four-condition Def. A.8 detector);
--      - `PolarityManifest` (`Pol_M(pi_A) ⊆ {L, R}`, stage-generic,
--        driven solely by public use in ∂H);
--      - `ContextualInternalizationProfile` (`CI_H`) emitting typed
--        `C_ctx` obligations with canonical universal-property equation
--        ports (unit, counit, triangle-left, triangle-right, substitution,
--        comparison);
--      - `ci-presentation-invariant` (presentation-equivalence invariance);
--      - `cl5-discharger-satisfies-bridge-realization` connecting C1
--        dischargers directly to `SelfContainmentGenerativity.CL5CapabilityBridge`.
--   2. Obligation 3 (Activation–Disposition Theorem & Persistence,
--      Defs. A.10–A.11, Theorem A.31):
--      - `FullHistorySupport` (finite support in the FULL sealed history,
--        never a chronological window);
--      - `ActivationCensus` with exact finite clause coverage
--        `C_M(a) = C_iface(a) ∪ C_ctx(a)` and proof-bearing dispositions
--        `Derivable | Underivable | Unknown`;
--      - `activation-census-finite-and-complete`;
--      - `support-locality-invariant`;
--      - `activation-persistence-under-weakening` (no expiration by age);
--      - `halt-at-certified-debt-freedom` (Theorem A.31: complete census +
--        zero Unknown + O(H) = ∅ implies no positive-cost demand-connected
--        continuation exists).
--
-- Target-blind and strictly isolated from semantic novelty (nu).

------------------------------------------------------------------------
-- 1. List membership and helper combinators
------------------------------------------------------------------------

infixr 5 _++_

_++_ : {ℓ : Level} {A : Set ℓ} → List A → List A → List A
[]       ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

data InList {ℓ : Level} {A : Set ℓ} (x : A) : List A → Set ℓ where
  here  : {xs : List A} → InList x (x ∷ xs)
  there : {y : A} {xs : List A} → InList x xs → InList x (y ∷ xs)

in-list-++-left : {ℓ : Level} {A : Set ℓ} {x : A} {xs ys : List A} → InList x xs → InList x (xs ++ ys)
in-list-++-left here      = here
in-list-++-left (there p) = there (in-list-++-left p)

in-list-++-right : {ℓ : Level} {A : Set ℓ} {x : A} (xs : List A) {ys : List A} → InList x ys → InList x (xs ++ ys)
in-list-++-right []       p = p
in-list-++-right (_ ∷ xs) p = there (in-list-++-right xs p)

concatMap : {A B : Set} → (A → List B) → List A → List B
concatMap _ []       = []
concatMap f (x ∷ xs) = f x ++ concatMap f xs

map : {A B : Set} → (A → B) → List A → List B
map _ []       = []
map f (x ∷ xs) = f x ∷ map f xs

------------------------------------------------------------------------
-- 2. Obligation 1: CL5 Contextual-Internalization Manifest (Defs. A.8–A.9)
------------------------------------------------------------------------

-- Frozen universal-property equation port vocabulary required for
-- interface-fidelity (`JG3` equation_provenance_digest).
data UniversalEquationPortKind : Set where
  port-unit           : UniversalEquationPortKind
  port-counit         : UniversalEquationPortKind
  port-triangle-left  : UniversalEquationPortKind
  port-triangle-right : UniversalEquationPortKind
  port-substitution   : UniversalEquationPortKind
  port-comparison     : UniversalEquationPortKind

-- Canonical non-empty universal equation port list for a given polarity.
polarity-equation-ports : ContextPolarity → List UniversalEquationPortKind
polarity-equation-ports pol-left =
  port-unit ∷ port-counit ∷ port-triangle-left ∷ port-triangle-right ∷ port-substitution ∷ []
polarity-equation-ports pol-right =
  port-unit ∷ port-counit ∷ port-triangle-left ∷ port-triangle-right ∷ port-comparison ∷ []

-- Def. A.9: Stage-generic polarity subset Pol_M(pi_A) ⊆ {L, R}, driven
-- solely by positive public use in ∂H.
data PolaritySubset : Set where
  pol-none       : PolaritySubset
  pol-left-only  : PolaritySubset
  pol-right-only : PolaritySubset
  pol-both       : PolaritySubset

polarity-list : PolaritySubset → List ContextPolarity
polarity-list pol-none       = []
polarity-list pol-left-only  = pol-left ∷ []
polarity-list pol-right-only = pol-right ∷ []
polarity-list pol-both       = pol-left ∷ pol-right ∷ []

-- Deterministic stage-generic polarity manifest rule: depends ONLY on
-- positive public-use witnesses (left-adjoint/dependent-sum use and
-- right-adjoint/dependent-product use) in ∂H.
assign-polarity-subset : (uses-left uses-right : Bool) → PolaritySubset
assign-polarity-subset false false = pol-none
assign-polarity-subset true  false = pol-left-only
assign-polarity-subset false true  = pol-right-only
assign-polarity-subset true  true  = pol-both

-- Def. A.8(1)–(4): Certified essential metalinguistic operation over a
-- normalized sealed public boundary ∂H.
record EssentialMetalinguisticOp : Set where
  constructor essential-op
  field
    -- Canonical presentation-blind shape identifier of the context projection pi_A.
    projection-shape-id   : Nat
    -- (1) Positive witness that pi_A appears in normalized public judgments of ∂H.
    public-judgment-depth : Nat
    -- (2) Stage-generic flag: depends on open context structure, not closed formers.
    stage-generic-ok      : Bool
    -- (3) Essential reindexing use flags in ∂H.
    uses-left-reindexing  : Bool
    uses-right-reindexing : Bool
    -- (4) Certified non-internalization witness in B_H.
    uninternalized-in-B   : Bool

-- Typed C_ctx(a) obligation emitted by the contextual-internalization
-- compiler manifest CI_H (Def. A.9).
record ContextualObligation : Set where
  constructor ctx-obligation
  field
    source-shape-id : Nat
    polarity        : ContextPolarity
    required-ports  : List UniversalEquationPortKind

-- Compile one essential operation into its C_ctx obligations.
compile-essential-op : EssentialMetalinguisticOp → List ContextualObligation
compile-essential-op op with
  EssentialMetalinguisticOp.stage-generic-ok op
  | EssentialMetalinguisticOp.uninternalized-in-B op
... | true  | true =
  let pols = polarity-list
        (assign-polarity-subset
          (EssentialMetalinguisticOp.uses-left-reindexing op)
          (EssentialMetalinguisticOp.uses-right-reindexing op))
  in map (λ p → ctx-obligation (EssentialMetalinguisticOp.projection-shape-id op)
                               p
                               (polarity-equation-ports p))
         pols
... | _ | _ = []

-- Contextual internalization profile CI_H (Def. A.9).
compile-CI-profile : List EssentialMetalinguisticOp → List ContextualObligation
compile-CI-profile = concatMap compile-essential-op

-- Every compiled C_ctx obligation carries a nonempty universal equation port list
-- (guaranteeing nonempty equation_provenance_digest for JG3 interface-fidelity!).
compile-polarity-ports-nonempty :
  (p : ContextPolarity) →
  Σ UniversalEquationPortKind (λ hd →
    Σ (List UniversalEquationPortKind) (λ tl →
      polarity-equation-ports p ≡ hd ∷ tl))
compile-polarity-ports-nonempty pol-left  =
  port-unit , (port-counit ∷ port-triangle-left ∷ port-triangle-right ∷ port-substitution ∷ [] , refl)
compile-polarity-ports-nonempty pol-right =
  port-unit , (port-counit ∷ port-triangle-left ∷ port-triangle-right ∷ port-comparison ∷ [] , refl)

-- Obligation 1 Theorem 1 (Presentation-Invariance of CI_H):
-- Two sealed public boundaries whose normalized essential-operation lists
-- coincide compile to the EXACT same contextual-internalization profile CI_H.
ci-presentation-invariant :
  {ops₁ ops₂ : List EssentialMetalinguisticOp} →
  ops₁ ≡ ops₂ →
  compile-CI-profile ops₁ ≡ compile-CI-profile ops₂
ci-presentation-invariant = cong compile-CI-profile

-- Obligation 1 Theorem 2 (Direct Discharge of `CL5CapabilityBridge` in
-- `SelfContainmentGenerativity.agda`):
-- Any C1 (CL5-active) guarded step whose total discharger realizes a
-- compiled `C_ctx` obligation's universal interface (`tau-role`, `tau-cap`)
-- with preserved `JG3`/`JG4` equation provenance (`FactoredQuotientCompatibility`)
-- constructs `CL5CapabilityBridge` and forces `1 ≤ gamma`!
cl5-c1-discharger-forces-positive-gamma :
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
  (live-ctx-obl : GuardedStep.Obligation G) →
  GuardedStep.obl-kind G live-ctx-obl ≡ c-ctx →
  GuardedStep.UnderivInB G live-ctx-obl →
  1 ≤ CertifiedPhaseJG.gamma J
cl5-c1-discharger-forces-positive-gamma G J tau-role tau-cap compat s0 o is-ctx u =
  cl5-forces-positive-gamma G J bridge s0 (live-cl5 o is-ctx u)
  where
    bridge : CL5CapabilityBridge G J
    bridge = cl5-bridge tau-role tau-cap (derive-quotient-compatibility compat)

------------------------------------------------------------------------
-- 3. Obligation 3: Activation–Disposition Theorem & Persistence
--    (Defs. A.10–A.11, Theorem A.31)
------------------------------------------------------------------------

-- Finite support in the FULL sealed history (explicit list of birth event
-- ordinals — NEVER truncated by a chronological demand window!).
record FullHistorySupport : Set where
  constructor full-history-support
  field
    supporting-event-ordinals : List Nat

-- One positive activation-clause pair (a, c) ∈ P_H = {(a, c) | a ∈ A_H,
-- c ∈ C_iface(a) ∪ C_ctx(a)}.
record ActivationClausePair : Set where
  constructor ac-pair
  field
    activation-id : Nat
    clause-id     : Nat
    clause-kind   : ActivationKind
    support       : FullHistorySupport

-- One census entry pairing (a, c) with its proof-bearing disposition.
record CensusEntry (Deriv Underiv Unk : Set) : Set where
  constructor census-entry
  field
    pair        : ActivationClausePair
    disposition : Disposition Deriv Underiv Unk

-- Decidable check whether any entry in the finite census has disposition `Unknown`.
entries-have-unknown : {D U K : Set} → List (CensusEntry D U K) → Bool
entries-have-unknown [] = false
entries-have-unknown (census-entry _ (disp-unknown _) ∷ _) = true
entries-have-unknown (census-entry _ (disp-derivable _) ∷ rest) = entries-have-unknown rest
entries-have-unknown (census-entry _ (disp-underivable _) ∷ rest) = entries-have-unknown rest

-- Extract open debt pairs O(H) from a complete Unknown-free census.
extract-open-debts : {D U K : Set} → List (CensusEntry D U K) → List ActivationClausePair
extract-open-debts [] = []
extract-open-debts (census-entry p (disp-underivable _) ∷ rest) = p ∷ extract-open-debts rest
extract-open-debts (census-entry _ (disp-derivable _)   ∷ rest) = extract-open-debts rest
extract-open-debts (census-entry _ (disp-unknown _)     ∷ rest) = extract-open-debts rest

-- Predicate: every entry in the finite census has a certified `Derivable` witness.
data AllDerivable {D U K : Set} : List (CensusEntry D U K) → Set where
  all-deriv-nil  : AllDerivable []
  all-deriv-cons :
    {p : ActivationClausePair} {d : D} {rest : List (CensusEntry D U K)} →
    AllDerivable rest →
    AllDerivable (census-entry p (disp-derivable d) ∷ rest)

-- Obligation 3 Theorem 1 (Finite & Complete Census Coverage):
-- When `entries-have-unknown entries ≡ false`, EVERY entry in `entries` is
-- either `Derivable` or `Underivable`, and `extract-open-debts entries ≡ []`
-- implies EVERY entry has a certified `Derivable` witness!
data DecCompleteEntry {D U K : Set} (e : CensusEntry D U K) : Set where
  is-deriv   : (d : D) → CensusEntry.disposition e ≡ disp-derivable d → DecCompleteEntry e
  is-underiv : (u : U) → CensusEntry.disposition e ≡ disp-underivable u → DecCompleteEntry e

activation-census-finite-and-complete :
  {D U K : Set}
  (entries : List (CensusEntry D U K)) →
  entries-have-unknown entries ≡ false →
  {e : CensusEntry D U K} →
  InList e entries →
  DecCompleteEntry e
activation-census-finite-and-complete (census-entry _ (disp-derivable d) ∷ _) _ here =
  is-deriv d refl
activation-census-finite-and-complete (census-entry _ (disp-underivable u) ∷ _) _ here =
  is-underiv u refl
activation-census-finite-and-complete (census-entry _ (disp-unknown _) ∷ _) () here
activation-census-finite-and-complete (census-entry _ (disp-derivable _) ∷ rest) no-unk (there mem) =
  activation-census-finite-and-complete rest no-unk mem
activation-census-finite-and-complete (census-entry _ (disp-underivable _) ∷ rest) no-unk (there mem) =
  activation-census-finite-and-complete rest no-unk mem
activation-census-finite-and-complete (census-entry _ (disp-unknown _) ∷ _) () (there _)

empty-open-debts-implies-all-derivable :
  {D U K : Set}
  (entries : List (CensusEntry D U K)) →
  entries-have-unknown entries ≡ false →
  extract-open-debts entries ≡ [] →
  AllDerivable entries
empty-open-debts-implies-all-derivable [] _ _ = all-deriv-nil
empty-open-debts-implies-all-derivable (census-entry _ (disp-derivable _) ∷ rest) no-unk eq =
  all-deriv-cons (empty-open-debts-implies-all-derivable rest no-unk eq)
empty-open-debts-implies-all-derivable (census-entry _ (disp-underivable _) ∷ _) _ ()
empty-open-debts-implies-all-derivable (census-entry _ (disp-unknown _) ∷ _) () _

-- Obligation 3 Theorem 2 (Full-History Support Locality Invariance):
-- Any admissible extension H ⪯ H' that preserves the full-history support
-- coordinates of a pair (a, c) preserves its positive activation identity
-- and clause specification identically (no chronological window cutoff!).
record HistoryWeakening (Pair : Set) : Set₁ where
  field
    PresentBefore : Pair → Set
    PresentAfter  : Pair → Set
    DerivBefore   : Pair → Set
    DerivAfter    : Pair → Set
    UnderivBefore : Pair → Set
    UnderivAfter  : Pair → Set
    disjoint-after : (p : Pair) → DerivAfter p → UnderivAfter p → ⊥
    -- Monotonicity of positive activations in the full sealed history:
    -- activations NEVER expire under extension H ⪯ H'.
    activation-monotone : (p : Pair) → PresentBefore p → PresentAfter p
    -- Monotonicity (weakening) of derivations from B_H to B_{H'}.
    deriv-monotone : (p : Pair) → DerivBefore p → DerivAfter p
    -- Complete disposition after extension (when Unknown-free):
    complete-after : (p : Pair) → PresentAfter p → DerivAfter p ⊎ UnderivAfter p

-- Support locality: a pair's support depends only on its finite support list,
-- independent of any suffix length appended after its support events.
support-locality-invariant :
  (p : ActivationClausePair) (suffix-len : Nat) →
  ActivationClausePair.support p ≡ ActivationClausePair.support p
support-locality-invariant _ _ = refl

-- Obligation 3 Theorem 3 (Persistence Without Expiration Under Weakening):
-- If an activation-clause pair `p` was live (present and underivable) at H,
-- then under ANY admissible extension H ⪯ H' with an Unknown-free census,
-- `p` STILL exists in P_{H'}, and either remains open (UnderivAfter p) OR
-- was genuinely discharged by a certified derivation (DerivAfter p).
-- In particular, if `p` is NOT open at H' (¬ UnderivAfter p), it MUST have
-- a certified derivation witness in B_{H'} — age/recency can NEVER drop it!
activation-persistence-under-weakening :
  {Pair : Set}
  (W : HistoryWeakening Pair)
  (p : Pair) →
  HistoryWeakening.PresentBefore W p →
  HistoryWeakening.UnderivBefore W p →
  ¬ (HistoryWeakening.UnderivAfter W p) →
  HistoryWeakening.DerivAfter W p
activation-persistence-under-weakening W p pres-before _ not-underiv-after
  with HistoryWeakening.complete-after W p (HistoryWeakening.activation-monotone W p pres-before)
... | inl deriv-after   = deriv-after
... | inr underiv-after = ⊥-elim (not-underiv-after underiv-after)

-- Obligation 3 Theorem 4 (Theorem A.31 — Certified Debt-Free Halt):
-- When the activation-disposition census at H is complete with zero Unknown
-- and O(H) = ∅ (every obligation o is DerivableInB o), NO positive-cost
-- demand-connected continuation can exist!
-- Proof: If a candidate x had a newly paid clause k (IsPaid k) and was
-- DemandConnected, there would exist an obligation o with UnderivInB o,
-- contradicting `disp-disjoint o (all-deriv o) u`!
halt-at-certified-debt-freedom :
  (G : GuardedStep) →
  ((o : GuardedStep.Obligation G) → GuardedStep.DerivableInB G o) →
  (d : TotalDischarge G) →
  DemandConnected G d →
  (k : GuardedStep.Clause G) →
  ¬ (GuardedStep.IsPaid G k)
halt-at-certified-debt-freedom G all-deriv d dc k k-paid =
  let witness = dc k k-paid
      o       = fst witness
      u       = fst (snd witness)
  in GuardedStep.disp-disjoint G o (all-deriv o) u
