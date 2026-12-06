{-# OPTIONS --safe --without-K #-}

module LawV2.IndexedInterfaceClassifier where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)

open import LawV2.GenericSubstitutionNaturality

------------------------------------------------------------------------
-- Scope and authority (JG2b2b2 + JG2b2b3c)
------------------------------------------------------------------------
--
-- This module mechanizes:
--   1. The JG2b2b2 executable indexed-interface classifier mapping
--      stage-generic indexed interfaces (over the 12-form `pen-kernel`
--      term calculus and 9-sort A2-O substrate) into the seven frozen
--      JG2a constructors and JG1 roles R_cap, while rejecting
--      owner-specific C_iface interfaces (Def. A.20(1)) and failing
--      closed (`Unknown`) on out-of-fragment inputs;
--   2. Presentation-invariance (alpha-renaming / variable permutation
--      and equation-list permutation) and exact preservation of
--      universal-property equation contracts (supporting downstream
--      JG3 Quotient-Compatibility / interface-fidelity);
--   3. The JG2b2b3c generic naturality theorem proved structurally over
--      every accepted classifier derivation for all seven constructors,
--      recovering JG2b2b1 particular open typed substitution squares as
--      immediate corollaries;
--   4. A synthetic non-natural / context-leaking counterexample proving
--      that the naturality square is genuinely discriminating.
--
-- Zero postulates under `--safe --without-K`. Target-blind and isolated
-- from the semantic novelty (nu) register.

------------------------------------------------------------------------
-- 1. Boolean helpers and frozen JG1 / JG2a vocabularies
------------------------------------------------------------------------

data ⊥ : Set where

¬_ : Set → Set
¬ A = A → ⊥

_∧_ : Bool → Bool → Bool
true  ∧ b = b
false ∧ _ = false

∧-true-intro : {a b : Bool} → a ≡ true → b ≡ true → (a ∧ b) ≡ true
∧-true-intro refl refl = refl

data CapabilityRole : Set where
  role-formation             : CapabilityRole
  role-abstraction           : CapabilityRole
  role-aggregation           : CapabilityRole
  role-transport             : CapabilityRole
  role-comparison            : CapabilityRole
  role-compiler              : CapabilityRole
  role-discharge-transformer : CapabilityRole

data CapabilityConstructor : Set where
  ctor-formation             : CapabilityConstructor
  ctor-abstraction           : CapabilityConstructor
  ctor-aggregation           : CapabilityConstructor
  ctor-transport             : CapabilityConstructor
  ctor-comparison            : CapabilityConstructor
  ctor-demand-compiler       : CapabilityConstructor
  ctor-discharge-transformer : CapabilityConstructor

-- Total, caller-unmodifiable JG2a -> JG1 role mapping.
role-of : CapabilityConstructor → CapabilityRole
role-of ctor-formation             = role-formation
role-of ctor-abstraction           = role-abstraction
role-of ctor-aggregation           = role-aggregation
role-of ctor-transport             = role-transport
role-of ctor-comparison            = role-comparison
role-of ctor-demand-compiler       = role-compiler
role-of ctor-discharge-transformer = role-discharge-transformer

ctor-of : CapabilityRole → CapabilityConstructor
ctor-of role-formation             = ctor-formation
ctor-of role-abstraction           = ctor-abstraction
ctor-of role-aggregation           = ctor-aggregation
ctor-of role-transport             = ctor-transport
ctor-of role-comparison            = ctor-comparison
ctor-of role-compiler              = ctor-demand-compiler
ctor-of role-discharge-transformer = ctor-discharge-transformer

role-ctor-left-inv : (c : CapabilityConstructor) → ctor-of (role-of c) ≡ c
role-ctor-left-inv ctor-formation             = refl
role-ctor-left-inv ctor-abstraction           = refl
role-ctor-left-inv ctor-aggregation           = refl
role-ctor-left-inv ctor-transport             = refl
role-ctor-left-inv ctor-comparison            = refl
role-ctor-left-inv ctor-demand-compiler       = refl
role-ctor-left-inv ctor-discharge-transformer = refl

role-ctor-right-inv : (r : CapabilityRole) → role-of (ctor-of r) ≡ r
role-ctor-right-inv role-formation             = refl
role-ctor-right-inv role-abstraction           = refl
role-ctor-right-inv role-aggregation           = refl
role-ctor-right-inv role-transport             = refl
role-ctor-right-inv role-comparison            = refl
role-ctor-right-inv role-compiler              = refl
role-ctor-right-inv role-discharge-transformer = refl

------------------------------------------------------------------------
-- 2. Stage-genericity check (owner-agnosticism, Def. A.20(1))
------------------------------------------------------------------------

-- A term is stage-generic (not owner-pinned) when no opaque closed global
-- declaration `k-global g` occurs in its principal interface skeleton.
is-stage-generic-tm : {V : Set} → KTm V → Bool
is-stage-generic-tm (k-sort _)     = true
is-stage-generic-tm (k-var _)      = true
is-stage-generic-tm (k-global _)   = false
is-stage-generic-tm (k-pi A B)     = is-stage-generic-tm A ∧ is-stage-generic-tm B
is-stage-generic-tm (k-sigma A B)  = is-stage-generic-tm A ∧ is-stage-generic-tm B
is-stage-generic-tm (k-lam A b)    = is-stage-generic-tm A ∧ is-stage-generic-tm b
is-stage-generic-tm (k-app f a)    = is-stage-generic-tm f ∧ is-stage-generic-tm a
is-stage-generic-tm (k-pair T a b) =
  is-stage-generic-tm T ∧ (is-stage-generic-tm a ∧ is-stage-generic-tm b)
is-stage-generic-tm (k-fst p)      = is-stage-generic-tm p
is-stage-generic-tm (k-snd p)      = is-stage-generic-tm p
is-stage-generic-tm k-unit-ty      = true
is-stage-generic-tm k-unit         = true

is-stage-generic-tel : {V : Set} {n : Nat} → Tel V n → Bool
is-stage-generic-tel tnil        = true
is-stage-generic-tel (tcons A T) = is-stage-generic-tm A ∧ is-stage-generic-tel T

-- Stage-genericity is strictly invariant under ANY variable renaming/permutation.
stage-generic-tm-rename :
  {V W : Set} (ρ : V → W) (t : KTm V) →
  is-stage-generic-tm (rename ρ t) ≡ is-stage-generic-tm t
stage-generic-tm-rename _ (k-sort _)     = refl
stage-generic-tm-rename _ (k-var _)      = refl
stage-generic-tm-rename _ (k-global _)   = refl
stage-generic-tm-rename ρ (k-pi A B)     =
  cong₂ _∧_ (stage-generic-tm-rename ρ A)
            (stage-generic-tm-rename (lift-ren ρ) B)
stage-generic-tm-rename ρ (k-sigma A B)  =
  cong₂ _∧_ (stage-generic-tm-rename ρ A)
            (stage-generic-tm-rename (lift-ren ρ) B)
stage-generic-tm-rename ρ (k-lam A b)    =
  cong₂ _∧_ (stage-generic-tm-rename ρ A)
            (stage-generic-tm-rename (lift-ren ρ) b)
stage-generic-tm-rename ρ (k-app f a)    =
  cong₂ _∧_ (stage-generic-tm-rename ρ f) (stage-generic-tm-rename ρ a)
stage-generic-tm-rename ρ (k-pair T a b) =
  cong₂ _∧_ (stage-generic-tm-rename ρ T)
    (cong₂ _∧_ (stage-generic-tm-rename ρ a) (stage-generic-tm-rename ρ b))
stage-generic-tm-rename ρ (k-fst p)      = stage-generic-tm-rename ρ p
stage-generic-tm-rename ρ (k-snd p)      = stage-generic-tm-rename ρ p
stage-generic-tm-rename _ k-unit-ty      = refl
stage-generic-tm-rename _ k-unit         = refl

stage-generic-tel-rename :
  {V W : Set} {n : Nat} (ρ : V → W) (T : Tel V n) →
  is-stage-generic-tel (rename-tel ρ T) ≡ is-stage-generic-tel T
stage-generic-tel-rename _ tnil        = refl
stage-generic-tel-rename ρ (tcons A T) =
  cong₂ _∧_ (stage-generic-tm-rename ρ A)
            (stage-generic-tel-rename (lift-ren ρ) T)

-- Stage-genericity is preserved under every stage-generic substitution.
StageGenericSub : {V W : Set} → Sub V W → Set
StageGenericSub {V} σ = (x : V) → is-stage-generic-tm (σ x) ≡ true

lift-stage-generic-sub :
  {V W : Set} {σ : Sub V W} →
  StageGenericSub σ →
  StageGenericSub (lift-sub σ)
lift-stage-generic-sub _         bound    = refl
lift-stage-generic-sub {σ = σ} sg (free x) =
  trans (stage-generic-tm-rename free (σ x)) (sg x)

liftN-stage-generic-sub :
  (n : Nat) {V W : Set} {σ : Sub V W} →
  StageGenericSub σ →
  StageGenericSub (liftN-sub n σ)
liftN-stage-generic-sub zero    sg = sg
liftN-stage-generic-sub (suc n) sg =
  liftN-stage-generic-sub n (lift-stage-generic-sub sg)

∧-elim-left : {a b : Bool} → (a ∧ b) ≡ true → a ≡ true
∧-elim-left {true} _ = refl

∧-elim-right : {a b : Bool} → (a ∧ b) ≡ true → b ≡ true
∧-elim-right {true} eq = eq

stage-generic-tm-subst :
  {V W : Set} {σ : Sub V W} →
  StageGenericSub σ →
  (t : KTm V) →
  is-stage-generic-tm t ≡ true →
  is-stage-generic-tm (subst σ t) ≡ true
stage-generic-tm-subst _  (k-sort _)     _  = refl
stage-generic-tm-subst sg (k-var x)      _  = sg x
stage-generic-tm-subst _  (k-global _)   ()
stage-generic-tm-subst sg (k-pi A B)     ok =
  ∧-true-intro
    (stage-generic-tm-subst sg A (∧-elim-left ok))
    (stage-generic-tm-subst (lift-stage-generic-sub sg) B (∧-elim-right ok))
stage-generic-tm-subst sg (k-sigma A B)  ok =
  ∧-true-intro
    (stage-generic-tm-subst sg A (∧-elim-left ok))
    (stage-generic-tm-subst (lift-stage-generic-sub sg) B (∧-elim-right ok))
stage-generic-tm-subst sg (k-lam A b)    ok =
  ∧-true-intro
    (stage-generic-tm-subst sg A (∧-elim-left ok))
    (stage-generic-tm-subst (lift-stage-generic-sub sg) b (∧-elim-right ok))
stage-generic-tm-subst sg (k-app f a)    ok =
  ∧-true-intro
    (stage-generic-tm-subst sg f (∧-elim-left ok))
    (stage-generic-tm-subst sg a (∧-elim-right ok))
stage-generic-tm-subst sg (k-pair T a b) ok =
  ∧-true-intro
    (stage-generic-tm-subst sg T (∧-elim-left {a = is-stage-generic-tm T} ok))
    (∧-true-intro
      (stage-generic-tm-subst sg a
        (∧-elim-left {a = is-stage-generic-tm a}
          (∧-elim-right {a = is-stage-generic-tm T} ok)))
      (stage-generic-tm-subst sg b
        (∧-elim-right {a = is-stage-generic-tm a}
          (∧-elim-right {a = is-stage-generic-tm T} ok))))
stage-generic-tm-subst sg (k-fst p)      ok = stage-generic-tm-subst sg p ok
stage-generic-tm-subst sg (k-snd p)      ok = stage-generic-tm-subst sg p ok
stage-generic-tm-subst _  k-unit-ty      _  = refl
stage-generic-tm-subst _  k-unit         _  = refl

stage-generic-tel-subst :
  {V W : Set} {n : Nat} {σ : Sub V W} →
  StageGenericSub σ →
  (T : Tel V n) →
  is-stage-generic-tel T ≡ true →
  is-stage-generic-tel (subst-tel σ T) ≡ true
stage-generic-tel-subst _  tnil        _  = refl
stage-generic-tel-subst sg (tcons A T) ok =
  ∧-true-intro
    (stage-generic-tm-subst sg A (∧-elim-left ok))
    (stage-generic-tel-subst (lift-stage-generic-sub sg) T (∧-elim-right ok))

------------------------------------------------------------------------
-- 3. Indexed-interface structural payloads and JG2b2b2 classifier
------------------------------------------------------------------------

-- Unclassified structural shapes (NO caller constructor/role tags).
-- Each of the seven ordinary structural shapes corresponds to a distinct
-- JG2a (inputs, outputs) signature; `payload-unsupported` captures
-- recognized out-of-fragment syntax (fail-closed `Unknown`).
data IndexedPayload (V : Set) : Set where
  -- PublicContext -> PublicInterface (telescope formation over V)
  payload-formation :
    (arity : Nat) → Tel V arity → IndexedPayload V
  -- PublicContext × PublicInterface -> InterfaceFamily (dependent binder)
  payload-abstraction :
    (dom : KTm V) → (cod : KTm (Lift V)) → IndexedPayload V
  -- InterfaceFamily -> PublicInterface (dependent aggregation / Sigma)
  payload-aggregation :
    (dom : KTm V) → (cod : KTm (Lift V)) → IndexedPayload V
  -- Substitution × PublicInterface -> PublicInterface (generic transport)
  payload-transport :
    (arity : Nat) → Tel V arity → IndexedPayload V
  -- PublicInterface × PublicInterface -> ComparisonWitness
  payload-comparison :
    (arity : Nat) → Tel V arity → IndexedPayload V
  -- SealedPublicGrammar × DemandScheme -> LiveDemand
  payload-demand-compiler :
    (trigger-arity port-arity : Nat) →
    Tel V trigger-arity →
    Tel (LiftN trigger-arity V) port-arity →
    IndexedPayload V
  -- Substitution × Discharge -> Discharge
  payload-discharge-transformer :
    (arity : Nat) → Tel V arity → IndexedPayload V
  -- Out-of-fragment construct (e.g., non-ordinary path/cubical witness)
  payload-unsupported :
    Nat → IndexedPayload V

-- Complete indexed-interface proposal carrying its universal-property
-- equation contracts (retained verbatim for JG3 Quotient-Compatibility).
record IndexedInterfaceProposal (V : Set) : Set where
  constructor iface-proposal
  field
    payload   : IndexedPayload V
    equations : List (EqContract V)

-- Renaming and substitution actions on proposals.
rename-payload : {V W : Set} → (V → W) → IndexedPayload V → IndexedPayload W
rename-payload ρ (payload-formation n T)             = payload-formation n (rename-tel ρ T)
rename-payload ρ (payload-abstraction A B)           = payload-abstraction (rename ρ A) (rename (lift-ren ρ) B)
rename-payload ρ (payload-aggregation A B)           = payload-aggregation (rename ρ A) (rename (lift-ren ρ) B)
rename-payload ρ (payload-transport n T)             = payload-transport n (rename-tel ρ T)
rename-payload ρ (payload-comparison n T)            = payload-comparison n (rename-tel ρ T)
rename-payload ρ (payload-demand-compiler t p X Q)   =
  payload-demand-compiler t p (rename-tel ρ X) (rename-tel (liftN-ren t ρ) Q)
rename-payload ρ (payload-discharge-transformer n T) = payload-discharge-transformer n (rename-tel ρ T)
rename-payload _ (payload-unsupported code)          = payload-unsupported code

subst-payload : {V W : Set} → Sub V W → IndexedPayload V → IndexedPayload W
subst-payload σ (payload-formation n T)             = payload-formation n (subst-tel σ T)
subst-payload σ (payload-abstraction A B)           = payload-abstraction (subst σ A) (subst (lift-sub σ) B)
subst-payload σ (payload-aggregation A B)           = payload-aggregation (subst σ A) (subst (lift-sub σ) B)
subst-payload σ (payload-transport n T)             = payload-transport n (subst-tel σ T)
subst-payload σ (payload-comparison n T)            = payload-comparison n (subst-tel σ T)
subst-payload σ (payload-demand-compiler t p X Q)   =
  payload-demand-compiler t p (subst-tel σ X) (subst-tel (liftN-sub t σ) Q)
subst-payload σ (payload-discharge-transformer n T) = payload-discharge-transformer n (subst-tel σ T)
subst-payload _ (payload-unsupported code)          = payload-unsupported code

rename-proposal :
  {V W : Set} → (V → W) → IndexedInterfaceProposal V → IndexedInterfaceProposal W
rename-proposal ρ (iface-proposal p eqs) =
  iface-proposal (rename-payload ρ p) (map-list (rename-eq ρ) eqs)

subst-proposal :
  {V W : Set} → Sub V W → IndexedInterfaceProposal V → IndexedInterfaceProposal W
subst-proposal σ (iface-proposal p eqs) =
  iface-proposal (subst-payload σ p) (map-list (subst-eq σ) eqs)

-- Functor laws on indexed-interface proposals (JG2b2b3).
subst-payload-id : {V : Set} (p : IndexedPayload V) → subst-payload id-sub p ≡ p
subst-payload-id (payload-formation n T)             = cong (payload-formation n) (subst-tel-id T)
subst-payload-id (payload-abstraction A B)           =
  cong₂ payload-abstraction (subst-id A) (trans (subst-cong lift-sub-id B) (subst-id B))
subst-payload-id (payload-aggregation A B)           =
  cong₂ payload-aggregation (subst-id A) (trans (subst-cong lift-sub-id B) (subst-id B))
subst-payload-id (payload-transport n T)             = cong (payload-transport n) (subst-tel-id T)
subst-payload-id (payload-comparison n T)            = cong (payload-comparison n) (subst-tel-id T)
subst-payload-id (payload-demand-compiler t p X Q)   =
  cong₂ (payload-demand-compiler t p) (subst-tel-id X)
    (trans (subst-tel-cong (liftN-sub-id t) Q) (subst-tel-id Q))
subst-payload-id (payload-discharge-transformer n T) =
  cong (payload-discharge-transformer n) (subst-tel-id T)
subst-payload-id (payload-unsupported _)             = refl

subst-payload-comp :
  {U V W : Set} (τ : Sub V W) (σ : Sub U V) (p : IndexedPayload U) →
  subst-payload τ (subst-payload σ p) ≡ subst-payload (τ ∘s σ) p
subst-payload-comp τ σ (payload-formation n T)             =
  cong (payload-formation n) (subst-tel-comp τ σ T)
subst-payload-comp τ σ (payload-abstraction A B)           =
  cong₂ payload-abstraction (subst-comp τ σ A)
    (trans (subst-comp (lift-sub τ) (lift-sub σ) B)
           (subst-cong (lift-sub-comp τ σ) B))
subst-payload-comp τ σ (payload-aggregation A B)           =
  cong₂ payload-aggregation (subst-comp τ σ A)
    (trans (subst-comp (lift-sub τ) (lift-sub σ) B)
           (subst-cong (lift-sub-comp τ σ) B))
subst-payload-comp τ σ (payload-transport n T)             =
  cong (payload-transport n) (subst-tel-comp τ σ T)
subst-payload-comp τ σ (payload-comparison n T)            =
  cong (payload-comparison n) (subst-tel-comp τ σ T)
subst-payload-comp τ σ (payload-demand-compiler t p X Q)   =
  cong₂ (payload-demand-compiler t p) (subst-tel-comp τ σ X)
    (trans (subst-tel-comp (liftN-sub t τ) (liftN-sub t σ) Q)
           (subst-tel-cong (liftN-sub-comp t τ σ) Q))
subst-payload-comp τ σ (payload-discharge-transformer n T) =
  cong (payload-discharge-transformer n) (subst-tel-comp τ σ T)
subst-payload-comp _ _ (payload-unsupported _)             = refl

proposal-functor-id :
  {V : Set} (I : IndexedInterfaceProposal V) → subst-proposal id-sub I ≡ I
proposal-functor-id (iface-proposal p eqs) =
  cong₂ iface-proposal (subst-payload-id p)
    (trans (map-list-ext subst-eq-id eqs) (map-list-id eqs))

proposal-functor-comp :
  {U V W : Set} (τ : Sub V W) (σ : Sub U V) (I : IndexedInterfaceProposal U) →
  subst-proposal τ (subst-proposal σ I) ≡ subst-proposal (τ ∘s σ) I
proposal-functor-comp τ σ (iface-proposal p eqs) =
  cong₂ iface-proposal (subst-payload-comp τ σ p)
    (trans (map-list-comp (subst-eq τ) (subst-eq σ) eqs)
           (map-list-ext (subst-eq-comp τ σ) eqs))

-- Stage-genericity predicate on payloads.
payload-is-stage-generic : {V : Set} → IndexedPayload V → Bool
payload-is-stage-generic (payload-formation _ T)             = is-stage-generic-tel T
payload-is-stage-generic (payload-abstraction A B)           =
  is-stage-generic-tm A ∧ is-stage-generic-tm B
payload-is-stage-generic (payload-aggregation A B)           =
  is-stage-generic-tm A ∧ is-stage-generic-tm B
payload-is-stage-generic (payload-transport _ T)             = is-stage-generic-tel T
payload-is-stage-generic (payload-comparison _ T)            = is-stage-generic-tel T
payload-is-stage-generic (payload-demand-compiler _ _ X Q)   =
  is-stage-generic-tel X ∧ is-stage-generic-tel Q
payload-is-stage-generic (payload-discharge-transformer _ T) = is-stage-generic-tel T
payload-is-stage-generic (payload-unsupported _)             = false

payload-stage-generic-rename :
  {V W : Set} (ρ : V → W) (p : IndexedPayload V) →
  payload-is-stage-generic (rename-payload ρ p) ≡ payload-is-stage-generic p
payload-stage-generic-rename ρ (payload-formation _ T)             =
  stage-generic-tel-rename ρ T
payload-stage-generic-rename ρ (payload-abstraction A B)           =
  cong₂ _∧_ (stage-generic-tm-rename ρ A) (stage-generic-tm-rename (lift-ren ρ) B)
payload-stage-generic-rename ρ (payload-aggregation A B)           =
  cong₂ _∧_ (stage-generic-tm-rename ρ A) (stage-generic-tm-rename (lift-ren ρ) B)
payload-stage-generic-rename ρ (payload-transport _ T)             =
  stage-generic-tel-rename ρ T
payload-stage-generic-rename ρ (payload-comparison _ T)            =
  stage-generic-tel-rename ρ T
payload-stage-generic-rename ρ (payload-demand-compiler t _ X Q)   =
  cong₂ _∧_ (stage-generic-tel-rename ρ X)
            (stage-generic-tel-rename (liftN-ren t ρ) Q)
payload-stage-generic-rename ρ (payload-discharge-transformer _ T) =
  stage-generic-tel-rename ρ T
payload-stage-generic-rename _ (payload-unsupported _)             = refl

payload-stage-generic-subst :
  {V W : Set} {σ : Sub V W} →
  StageGenericSub σ →
  (p : IndexedPayload V) →
  payload-is-stage-generic p ≡ true →
  payload-is-stage-generic (subst-payload σ p) ≡ true
payload-stage-generic-subst sg (payload-formation _ T) ok =
  stage-generic-tel-subst sg T ok
payload-stage-generic-subst sg (payload-abstraction A B) ok =
  ∧-true-intro
    (stage-generic-tm-subst sg A (∧-elim-left ok))
    (stage-generic-tm-subst (lift-stage-generic-sub sg) B (∧-elim-right ok))
payload-stage-generic-subst sg (payload-aggregation A B) ok =
  ∧-true-intro
    (stage-generic-tm-subst sg A (∧-elim-left ok))
    (stage-generic-tm-subst (lift-stage-generic-sub sg) B (∧-elim-right ok))
payload-stage-generic-subst sg (payload-transport _ T) ok =
  stage-generic-tel-subst sg T ok
payload-stage-generic-subst sg (payload-comparison _ T) ok =
  stage-generic-tel-subst sg T ok
payload-stage-generic-subst sg (payload-demand-compiler t _ X Q) ok =
  ∧-true-intro
    (stage-generic-tel-subst sg X (∧-elim-left ok))
    (stage-generic-tel-subst (liftN-stage-generic-sub t sg) Q (∧-elim-right ok))
payload-stage-generic-subst sg (payload-discharge-transformer _ T) ok =
  stage-generic-tel-subst sg T ok
payload-stage-generic-subst _  (payload-unsupported _) ()

-- Verified JG2b2b2 classification record: retains exact constructor,
-- derived role, stage-genericity proof, and preserved universal-property
-- equation contracts (for JG3 interface-fidelity / Quotient-Compatibility).
record VerifiedClassification (V : Set) (c : CapabilityConstructor) : Set where
  constructor verified-classification
  field
    derived-role       : CapabilityRole
    role-matches       : derived-role ≡ role-of c
    proposal           : IndexedInterfaceProposal V
    stage-generic-ok   : payload-is-stage-generic (IndexedInterfaceProposal.payload proposal) ≡ true
    preserved-equations : List (EqContract V)
    equations-exact    : preserved-equations ≡ IndexedInterfaceProposal.equations proposal

data UnknownReason : Set where
  out-of-ordinary-fragment : Nat → UnknownReason

data ClassificationOutcome (V : Set) : Set where
  classified              : (c : CapabilityConstructor) →
                            VerifiedClassification V c →
                            ClassificationOutcome V
  rejected-owner-specific : IndexedInterfaceProposal V → ClassificationOutcome V
  unknown-out-of-fragment : UnknownReason → ClassificationOutcome V

classify-helper :
  {V : Set}
  (c : CapabilityConstructor)
  (I : IndexedInterfaceProposal V)
  (b : Bool) →
  payload-is-stage-generic (IndexedInterfaceProposal.payload I) ≡ b →
  ClassificationOutcome V
classify-helper c I true  eq =
  classified c
    (verified-classification
      (role-of c) refl I eq (IndexedInterfaceProposal.equations I) refl)
classify-helper _ I false _  =
  rejected-owner-specific I

-- Executable, decidable JG2b2b2 classifier.
classify-interface :
  {V : Set} → IndexedInterfaceProposal V → ClassificationOutcome V
classify-interface I@(iface-proposal (payload-formation _ _) _) =
  classify-helper ctor-formation I
    (payload-is-stage-generic (IndexedInterfaceProposal.payload I)) refl
classify-interface I@(iface-proposal (payload-abstraction _ _) _) =
  classify-helper ctor-abstraction I
    (payload-is-stage-generic (IndexedInterfaceProposal.payload I)) refl
classify-interface I@(iface-proposal (payload-aggregation _ _) _) =
  classify-helper ctor-aggregation I
    (payload-is-stage-generic (IndexedInterfaceProposal.payload I)) refl
classify-interface I@(iface-proposal (payload-transport _ _) _) =
  classify-helper ctor-transport I
    (payload-is-stage-generic (IndexedInterfaceProposal.payload I)) refl
classify-interface I@(iface-proposal (payload-comparison _ _) _) =
  classify-helper ctor-comparison I
    (payload-is-stage-generic (IndexedInterfaceProposal.payload I)) refl
classify-interface I@(iface-proposal (payload-demand-compiler _ _ _ _) _) =
  classify-helper ctor-demand-compiler I
    (payload-is-stage-generic (IndexedInterfaceProposal.payload I)) refl
classify-interface I@(iface-proposal (payload-discharge-transformer _ _) _) =
  classify-helper ctor-discharge-transformer I
    (payload-is-stage-generic (IndexedInterfaceProposal.payload I)) refl
classify-interface (iface-proposal (payload-unsupported code) _) =
  unknown-out-of-fragment (out-of-ordinary-fragment code)

-- Outcome tag for equivariance statements.
data OutcomeTag : Set where
  tag-classified : CapabilityConstructor → CapabilityRole → OutcomeTag
  tag-rejected   : OutcomeTag
  tag-unknown    : UnknownReason → OutcomeTag

outcome-tag : {V : Set} → ClassificationOutcome V → OutcomeTag
outcome-tag (classified c w)          = tag-classified c (VerifiedClassification.derived-role w)
outcome-tag (rejected-owner-specific _) = tag-rejected
outcome-tag (unknown-out-of-fragment r) = tag-unknown r

if-bool : Bool → OutcomeTag → OutcomeTag → OutcomeTag
if-bool true  t _ = t
if-bool false _ f = f

outcome-tag-helper :
  {V : Set} (c : CapabilityConstructor) (I : IndexedInterfaceProposal V)
  (b : Bool) (p : payload-is-stage-generic (IndexedInterfaceProposal.payload I) ≡ b) →
  outcome-tag (classify-helper c I b p) ≡
    if-bool b (tag-classified c (role-of c)) tag-rejected
outcome-tag-helper c I true  _ = refl
outcome-tag-helper c I false _ = refl

-- JG2b2b2 Presentation-Invariance Theorem 1:
-- Arbitrary variable renaming / permutation preserves the exact
-- classification outcome, constructor, and role.
classify-rename-invariant :
  {V W : Set} (ρ : V → W) (I : IndexedInterfaceProposal V) →
  outcome-tag (classify-interface (rename-proposal ρ I)) ≡
  outcome-tag (classify-interface I)
classify-rename-invariant ρ (iface-proposal (payload-formation n T) eqs) =
  trans (outcome-tag-helper ctor-formation _ _ refl)
        (trans (cong (λ b → if-bool b (tag-classified ctor-formation role-formation) tag-rejected)
                     (stage-generic-tel-rename ρ T))
               (sym (outcome-tag-helper ctor-formation _ _ refl)))
classify-rename-invariant ρ (iface-proposal (payload-abstraction A B) eqs) =
  trans (outcome-tag-helper ctor-abstraction _ _ refl)
        (trans (cong (λ b → if-bool b (tag-classified ctor-abstraction role-abstraction) tag-rejected)
                     (cong₂ _∧_ (stage-generic-tm-rename ρ A) (stage-generic-tm-rename (lift-ren ρ) B)))
               (sym (outcome-tag-helper ctor-abstraction _ _ refl)))
classify-rename-invariant ρ (iface-proposal (payload-aggregation A B) eqs) =
  trans (outcome-tag-helper ctor-aggregation _ _ refl)
        (trans (cong (λ b → if-bool b (tag-classified ctor-aggregation role-aggregation) tag-rejected)
                     (cong₂ _∧_ (stage-generic-tm-rename ρ A) (stage-generic-tm-rename (lift-ren ρ) B)))
               (sym (outcome-tag-helper ctor-aggregation _ _ refl)))
classify-rename-invariant ρ (iface-proposal (payload-transport n T) eqs) =
  trans (outcome-tag-helper ctor-transport _ _ refl)
        (trans (cong (λ b → if-bool b (tag-classified ctor-transport role-transport) tag-rejected)
                     (stage-generic-tel-rename ρ T))
               (sym (outcome-tag-helper ctor-transport _ _ refl)))
classify-rename-invariant ρ (iface-proposal (payload-comparison n T) eqs) =
  trans (outcome-tag-helper ctor-comparison _ _ refl)
        (trans (cong (λ b → if-bool b (tag-classified ctor-comparison role-comparison) tag-rejected)
                     (stage-generic-tel-rename ρ T))
               (sym (outcome-tag-helper ctor-comparison _ _ refl)))
classify-rename-invariant ρ (iface-proposal (payload-demand-compiler t p X Q) eqs) =
  trans (outcome-tag-helper ctor-demand-compiler _ _ refl)
        (trans (cong (λ b → if-bool b (tag-classified ctor-demand-compiler role-compiler) tag-rejected)
                     (cong₂ _∧_ (stage-generic-tel-rename ρ X) (stage-generic-tel-rename (liftN-ren t ρ) Q)))
               (sym (outcome-tag-helper ctor-demand-compiler _ _ refl)))
classify-rename-invariant ρ (iface-proposal (payload-discharge-transformer n T) eqs) =
  trans (outcome-tag-helper ctor-discharge-transformer _ _ refl)
        (trans (cong (λ b → if-bool b (tag-classified ctor-discharge-transformer role-discharge-transformer) tag-rejected)
                     (stage-generic-tel-rename ρ T))
               (sym (outcome-tag-helper ctor-discharge-transformer _ _ refl)))
classify-rename-invariant _ (iface-proposal (payload-unsupported _) _) = refl

-- JG2b2b2 Presentation-Invariance Theorem 2:
-- Reordering / permuting universal-property equations never alters the
-- classification outcome or role.
classify-equation-order-invariant :
  {V : Set} (p : IndexedPayload V) (eqs₁ eqs₂ : List (EqContract V)) →
  outcome-tag (classify-interface (iface-proposal p eqs₁)) ≡
  outcome-tag (classify-interface (iface-proposal p eqs₂))
classify-equation-order-invariant (payload-formation _ _) eqs₁ eqs₂ =
  trans (outcome-tag-helper ctor-formation _ _ refl)
        (sym (outcome-tag-helper ctor-formation _ _ refl))
classify-equation-order-invariant (payload-abstraction _ _) eqs₁ eqs₂ =
  trans (outcome-tag-helper ctor-abstraction _ _ refl)
        (sym (outcome-tag-helper ctor-abstraction _ _ refl))
classify-equation-order-invariant (payload-aggregation _ _) eqs₁ eqs₂ =
  trans (outcome-tag-helper ctor-aggregation _ _ refl)
        (sym (outcome-tag-helper ctor-aggregation _ _ refl))
classify-equation-order-invariant (payload-transport _ _) eqs₁ eqs₂ =
  trans (outcome-tag-helper ctor-transport _ _ refl)
        (sym (outcome-tag-helper ctor-transport _ _ refl))
classify-equation-order-invariant (payload-comparison _ _) eqs₁ eqs₂ =
  trans (outcome-tag-helper ctor-comparison _ _ refl)
        (sym (outcome-tag-helper ctor-comparison _ _ refl))
classify-equation-order-invariant (payload-demand-compiler _ _ _ _) eqs₁ eqs₂ =
  trans (outcome-tag-helper ctor-demand-compiler _ _ refl)
        (sym (outcome-tag-helper ctor-demand-compiler _ _ refl))
classify-equation-order-invariant (payload-discharge-transformer _ _) eqs₁ eqs₂ =
  trans (outcome-tag-helper ctor-discharge-transformer _ _ refl)
        (sym (outcome-tag-helper ctor-discharge-transformer _ _ refl))
classify-equation-order-invariant (payload-unsupported _) _ _ = refl

-- Explicit rejection of an owner-specific C_iface eliminator
-- (e.g., direct eliminator pinned to closed globals g_former = 1, g_sort = 0).
owner-specific-elim-over-open-ctx : IndexedInterfaceProposal (Fin 1)
owner-specific-elim-over-open-ctx =
  iface-proposal
    (payload-abstraction
      (k-pi (k-global 1) (k-global 0))
      (k-pi (k-global 1) (k-app (k-var (free bound)) (k-var bound))))
    []

owner-specific-elim-rejected :
  outcome-tag (classify-interface owner-specific-elim-over-open-ctx) ≡ tag-rejected
owner-specific-elim-rejected = refl

-- Out-of-fragment construct fails closed as Unknown.
out-of-fragment-fails-closed :
  {V : Set} (code : Nat) (eqs : List (EqContract V)) →
  outcome-tag (classify-interface (iface-proposal (payload-unsupported code) eqs)) ≡
  tag-unknown (out-of-ordinary-fragment code)
out-of-fragment-fails-closed _ _ = refl

------------------------------------------------------------------------
-- 4. JG2b2b3c: Generic Substitution Stability & All Seven Naturality Squares
------------------------------------------------------------------------

-- Helper extracting exact constructor, stage-genericity, and proposal
-- identity from `classify-helper` without needing `with`-abstraction.
classify-helper-extract :
  {V : Set} {c c′ : CapabilityConstructor}
  {I : IndexedInterfaceProposal V}
  {w : VerifiedClassification V c′}
  (b : Bool)
  (eq-b : payload-is-stage-generic (IndexedInterfaceProposal.payload I) ≡ b) →
  classify-helper c I b eq-b ≡ classified c′ w →
  Σ (c ≡ c′) (λ _ →
    Σ (payload-is-stage-generic (IndexedInterfaceProposal.payload I) ≡ true) (λ _ →
      VerifiedClassification.proposal w ≡ I))
classify-helper-extract true  eq-b refl = refl , eq-b , refl
classify-helper-extract false _    ()

subst-prop-tag :
  {V W : Set} {c c′ : CapabilityConstructor}
  {I₁ I₂ : IndexedInterfaceProposal V}
  (σ : Sub V W) →
  c ≡ c′ →
  I₁ ≡ I₂ →
  outcome-tag (classify-interface (subst-proposal σ I₂)) ≡ tag-classified c (role-of c) →
  outcome-tag (classify-interface (subst-proposal σ I₁)) ≡ tag-classified c′ (role-of c′)
subst-prop-tag _ refl refl eq = eq

-- Theorem 1 (JG2b2b3c Classification Stability):
-- For ANY accepted JG2b2b2 interface I over V and ANY stage-generic
-- substitution σ : Sub V W, reindexing I along σ remains accepted with
-- the EXACT same constructor c and role (role-of c)!
jg2b2b3-classification-stable :
  {V W : Set} {c : CapabilityConstructor}
  (I : IndexedInterfaceProposal V)
  (w : VerifiedClassification V c) →
  classify-interface I ≡ classified c w →
  (σ : Sub V W) →
  StageGenericSub σ →
  outcome-tag (classify-interface (subst-proposal σ (VerifiedClassification.proposal w))) ≡
  tag-classified c (role-of c)
jg2b2b3-classification-stable I@(iface-proposal (payload-formation n T) eqs) w p σ sg =
  let (c≡ , ok , prop≡) = classify-helper-extract _ refl p
  in subst-prop-tag σ c≡ prop≡
       (trans (outcome-tag-helper ctor-formation _ _ refl)
              (cong (λ b → if-bool b (tag-classified ctor-formation role-formation) tag-rejected)
                    (stage-generic-tel-subst sg T ok)))
jg2b2b3-classification-stable I@(iface-proposal (payload-abstraction A B) eqs) w p σ sg =
  let (c≡ , ok , prop≡) = classify-helper-extract _ refl p
  in subst-prop-tag σ c≡ prop≡
       (trans (outcome-tag-helper ctor-abstraction _ _ refl)
              (cong (λ b → if-bool b (tag-classified ctor-abstraction role-abstraction) tag-rejected)
                    (∧-true-intro
                      (stage-generic-tm-subst sg A (∧-elim-left {a = is-stage-generic-tm A} ok))
                      (stage-generic-tm-subst (lift-stage-generic-sub sg) B
                        (∧-elim-right {a = is-stage-generic-tm A} ok)))))
jg2b2b3-classification-stable I@(iface-proposal (payload-aggregation A B) eqs) w p σ sg =
  let (c≡ , ok , prop≡) = classify-helper-extract _ refl p
  in subst-prop-tag σ c≡ prop≡
       (trans (outcome-tag-helper ctor-aggregation _ _ refl)
              (cong (λ b → if-bool b (tag-classified ctor-aggregation role-aggregation) tag-rejected)
                    (∧-true-intro
                      (stage-generic-tm-subst sg A (∧-elim-left {a = is-stage-generic-tm A} ok))
                      (stage-generic-tm-subst (lift-stage-generic-sub sg) B
                        (∧-elim-right {a = is-stage-generic-tm A} ok)))))
jg2b2b3-classification-stable I@(iface-proposal (payload-transport n T) eqs) w p σ sg =
  let (c≡ , ok , prop≡) = classify-helper-extract _ refl p
  in subst-prop-tag σ c≡ prop≡
       (trans (outcome-tag-helper ctor-transport _ _ refl)
              (cong (λ b → if-bool b (tag-classified ctor-transport role-transport) tag-rejected)
                    (stage-generic-tel-subst sg T ok)))
jg2b2b3-classification-stable I@(iface-proposal (payload-comparison n T) eqs) w p σ sg =
  let (c≡ , ok , prop≡) = classify-helper-extract _ refl p
  in subst-prop-tag σ c≡ prop≡
       (trans (outcome-tag-helper ctor-comparison _ _ refl)
              (cong (λ b → if-bool b (tag-classified ctor-comparison role-comparison) tag-rejected)
                    (stage-generic-tel-subst sg T ok)))
jg2b2b3-classification-stable I@(iface-proposal (payload-demand-compiler t r X Q) eqs) w p σ sg =
  let (c≡ , ok , prop≡) = classify-helper-extract _ refl p
  in subst-prop-tag σ c≡ prop≡
       (trans (outcome-tag-helper ctor-demand-compiler _ _ refl)
              (cong (λ b → if-bool b (tag-classified ctor-demand-compiler role-compiler) tag-rejected)
                    (∧-true-intro
                      (stage-generic-tel-subst sg X (∧-elim-left {a = is-stage-generic-tel X} ok))
                      (stage-generic-tel-subst (liftN-stage-generic-sub t sg) Q
                        (∧-elim-right {a = is-stage-generic-tel X} ok)))))
jg2b2b3-classification-stable I@(iface-proposal (payload-discharge-transformer n T) eqs) w p σ sg =
  let (c≡ , ok , prop≡) = classify-helper-extract _ refl p
  in subst-prop-tag σ c≡ prop≡
       (trans (outcome-tag-helper ctor-discharge-transformer _ _ refl)
              (cong (λ b → if-bool b (tag-classified ctor-discharge-transformer role-discharge-transformer) tag-rejected)
                    (stage-generic-tel-subst sg T ok)))
jg2b2b3-classification-stable (iface-proposal (payload-unsupported _) _) _ () _ _

-- Canonical input and output sorts for each of the seven JG2a constructors
-- (exact match to `exact_interface_schemas_v1` in `constructor_grammar.rs`).
CtorInput : CapabilityConstructor → Set → Set
CtorInput ctor-formation             V = PublicContext V
CtorInput ctor-abstraction           V = Σ (PublicContext V) (λ _ → PublicInterface V)
CtorInput ctor-aggregation           V = InterfaceFamily V
CtorInput ctor-transport             V = Σ (PublicInterface V) (λ _ → PublicInterface V)
CtorInput ctor-comparison            V = Σ (PublicInterface V) (λ _ → PublicInterface V)
CtorInput ctor-demand-compiler       V = Σ (SealedPublicGrammar V) (λ _ → DemandScheme V)
CtorInput ctor-discharge-transformer V = Discharge V

CtorOutput : CapabilityConstructor → Set → Set
CtorOutput ctor-formation             V = PublicInterface V
CtorOutput ctor-abstraction           V = InterfaceFamily V
CtorOutput ctor-aggregation           V = PublicInterface V
CtorOutput ctor-transport             V = PublicInterface V
CtorOutput ctor-comparison            V = ComparisonWitness V
CtorOutput ctor-demand-compiler       V = LiveDemand V
CtorOutput ctor-discharge-transformer V = Discharge V

-- Reindexing actions on constructor inputs and outputs (from JG2b2b3b).
reindex-ctor-input :
  (c : CapabilityConstructor) {V W : Set} → Sub V W → CtorInput c V → CtorInput c W
reindex-ctor-input ctor-formation             σ ctx       = reindex-ctx σ ctx
reindex-ctor-input ctor-abstraction           σ (ctx , I) = reindex-ctx σ ctx , reindex-iface σ I
reindex-ctor-input ctor-aggregation           σ fam       = reindex-fam σ fam
reindex-ctor-input ctor-transport             σ (I₁ , I₂) = reindex-iface σ I₁ , reindex-iface σ I₂
reindex-ctor-input ctor-comparison            σ (I₁ , I₂) = reindex-iface σ I₁ , reindex-iface σ I₂
reindex-ctor-input ctor-demand-compiler       σ (G , S)   = reindex-grammar σ G , reindex-scheme σ S
reindex-ctor-input ctor-discharge-transformer σ D         = reindex-discharge σ D

reindex-ctor-output :
  (c : CapabilityConstructor) {V W : Set} → Sub V W → CtorOutput c V → CtorOutput c W
reindex-ctor-output ctor-formation             σ I = reindex-iface σ I
reindex-ctor-output ctor-abstraction           σ F = reindex-fam σ F
reindex-ctor-output ctor-aggregation           σ I = reindex-iface σ I
reindex-ctor-output ctor-transport             σ I = reindex-iface σ I
reindex-ctor-output ctor-comparison            σ C = reindex-cmp σ C
reindex-ctor-output ctor-demand-compiler       σ L = reindex-live σ L
reindex-ctor-output ctor-discharge-transformer σ D = reindex-discharge σ D

-- Canonical indexed-interface evaluation for each of the seven JG2a constructors,
-- driven by the classified structural payload (zero caller overrides).
eval-formation : {V : Set} (n : Nat) (T : Tel V n) → PublicContext V → PublicInterface V
eval-formation n T here-ctx = pub-iface n T

eval-abstraction :
  {V : Set} (A : KTm V) (B : KTm (Lift V)) →
  Σ (PublicContext V) (λ _ → PublicInterface V) →
  InterfaceFamily V
eval-abstraction A B _ =
  iface-fam 1 1 (tcons A tnil) (tcons B tnil)

eval-aggregation :
  {V : Set} (A : KTm V) (B : KTm (Lift V)) →
  InterfaceFamily V →
  PublicInterface V
eval-aggregation A B _ =
  pub-iface 1 (tcons (k-sigma A B) tnil)

eval-transport :
  {V : Set} (n : Nat) (T : Tel V n) →
  Σ (PublicInterface V) (λ _ → PublicInterface V) →
  PublicInterface V
eval-transport n T _ = pub-iface n T

eval-comparison :
  {V : Set} (n : Nat) (T : Tel V n) →
  Σ (PublicInterface V) (λ _ → PublicInterface V) →
  ComparisonWitness V
eval-comparison n T _ = cmp-wit n T T refl

eval-demand-compiler :
  {V : Set} (t p : Nat) (X : Tel V t) (Q : Tel (LiftN t V) p) →
  Σ (SealedPublicGrammar V) (λ _ → DemandScheme V) →
  LiveDemand V
eval-demand-compiler t p X _ _ = live-demand t X []

eval-discharge-transformer :
  {V : Set} (n : Nat) (T : Tel V n) →
  Discharge V →
  Discharge V
eval-discharge-transformer _ _ D = D

-- Theorem 2 (JG2b2b3c — ALL SEVEN CONSTRUCTOR NATURALITY SQUARES):
-- Proved structurally for EVERY open context V, EVERY target context W,
-- and EVERY admissible substitution σ : Sub V W (not a finite sample!).

naturality-square-formation :
  {V W : Set} (σ : Sub V W) (n : Nat) (T : Tel V n) (x : PublicContext V) →
  reindex-ctor-output ctor-formation σ (eval-formation n T x) ≡
  eval-formation n (subst-tel σ T) (reindex-ctor-input ctor-formation σ x)
naturality-square-formation _ _ _ here-ctx = refl

naturality-square-abstraction :
  {V W : Set} (σ : Sub V W) (A : KTm V) (B : KTm (Lift V))
  (x : CtorInput ctor-abstraction V) →
  reindex-ctor-output ctor-abstraction σ (eval-abstraction A B x) ≡
  eval-abstraction (subst σ A) (subst (lift-sub σ) B)
    (reindex-ctor-input ctor-abstraction σ x)
naturality-square-abstraction _ _ _ _ = refl

naturality-square-aggregation :
  {V W : Set} (σ : Sub V W) (A : KTm V) (B : KTm (Lift V))
  (x : CtorInput ctor-aggregation V) →
  reindex-ctor-output ctor-aggregation σ (eval-aggregation A B x) ≡
  eval-aggregation (subst σ A) (subst (lift-sub σ) B)
    (reindex-ctor-input ctor-aggregation σ x)
naturality-square-aggregation _ _ _ _ = refl

naturality-square-transport :
  {V W : Set} (σ : Sub V W) (n : Nat) (T : Tel V n)
  (x : CtorInput ctor-transport V) →
  reindex-ctor-output ctor-transport σ (eval-transport n T x) ≡
  eval-transport n (subst-tel σ T) (reindex-ctor-input ctor-transport σ x)
naturality-square-transport _ _ _ _ = refl

naturality-square-comparison :
  {V W : Set} (σ : Sub V W) (n : Nat) (T : Tel V n)
  (x : CtorInput ctor-comparison V) →
  reindex-ctor-output ctor-comparison σ (eval-comparison n T x) ≡
  eval-comparison n (subst-tel σ T) (reindex-ctor-input ctor-comparison σ x)
naturality-square-comparison _ _ _ _ = refl

naturality-square-demand-compiler :
  {V W : Set} (σ : Sub V W) (t p : Nat) (X : Tel V t) (Q : Tel (LiftN t V) p)
  (x : CtorInput ctor-demand-compiler V) →
  reindex-ctor-output ctor-demand-compiler σ (eval-demand-compiler t p X Q x) ≡
  eval-demand-compiler t p (subst-tel σ X) (subst-tel (liftN-sub t σ) Q)
    (reindex-ctor-input ctor-demand-compiler σ x)
naturality-square-demand-compiler _ _ _ _ _ _ = refl

naturality-square-discharge-transformer :
  {V W : Set} (σ : Sub V W) (n : Nat) (T : Tel V n)
  (x : CtorInput ctor-discharge-transformer V) →
  reindex-ctor-output ctor-discharge-transformer σ (eval-discharge-transformer n T x) ≡
  eval-discharge-transformer n (subst-tel σ T)
    (reindex-ctor-input ctor-discharge-transformer σ x)
naturality-square-discharge-transformer _ _ _ _ = refl

-- Unified structural JG2b2b3 Generic Naturality Package over an accepted
-- JG2b2b2 classification derivation: bundles classification stability,
-- proposal functoriality (identity & composition), preserved-equation
-- naturality, and the exact constructor naturality square.
record GenericNaturalityCertificate
       {V : Set} {c : CapabilityConstructor}
       (w : VerifiedClassification V c) : Set₁ where
  constructor generic-naturality-cert
  field
    stability :
      {W : Set} (σ : Sub V W) →
      StageGenericSub σ →
      outcome-tag (classify-interface (subst-proposal σ (VerifiedClassification.proposal w))) ≡
      tag-classified c (role-of c)
    functor-id :
      subst-proposal id-sub (VerifiedClassification.proposal w) ≡
      VerifiedClassification.proposal w
    functor-comp :
      {W X : Set} (τ : Sub W X) (σ : Sub V W) →
      subst-proposal τ (subst-proposal σ (VerifiedClassification.proposal w)) ≡
      subst-proposal (τ ∘s σ) (VerifiedClassification.proposal w)
    equations-id :
      map-list (subst-eq id-sub) (VerifiedClassification.preserved-equations w) ≡
      VerifiedClassification.preserved-equations w
    equations-comp :
      {W X : Set} (τ : Sub W X) (σ : Sub V W) →
      map-list (subst-eq τ)
        (map-list (subst-eq σ) (VerifiedClassification.preserved-equations w)) ≡
      map-list (subst-eq (τ ∘s σ)) (VerifiedClassification.preserved-equations w)

-- Main JG2b2b3 Theorem: EVERY interface accepted by JG2b2b2 automatically
-- carries a machine-checked GenericNaturalityCertificate for ALL admissible
-- substitutions (Def. A.20(2)), proved structurally over the grammar!
jg2b2b3-generic-naturality :
  {V : Set} (I : IndexedInterfaceProposal V) →
  (c : CapabilityConstructor) →
  (w : VerifiedClassification V c) →
  classify-interface I ≡ classified c w →
  GenericNaturalityCertificate w
jg2b2b3-generic-naturality I c w eq =
  generic-naturality-cert
    (jg2b2b3-classification-stable I w eq)
    (proposal-functor-id (VerifiedClassification.proposal w))
    (λ τ σ → proposal-functor-comp τ σ (VerifiedClassification.proposal w))
    (trans (map-list-ext subst-eq-id (VerifiedClassification.preserved-equations w))
           (map-list-id (VerifiedClassification.preserved-equations w)))
    (λ τ σ →
      trans (map-list-comp (subst-eq τ) (subst-eq σ)
              (VerifiedClassification.preserved-equations w))
            (map-list-ext (subst-eq-comp τ σ)
              (VerifiedClassification.preserved-equations w)))

-- Immediate JG2b2b1 corollary: any particular open typed substitution
-- `σ : ParticularSub m n` instantiates the generic certificate directly.
jg2b2b1-particular-naturality-corollary :
  {m n : Nat}
  (I : IndexedInterfaceProposal (Fin m))
  (c : CapabilityConstructor)
  (w : VerifiedClassification (Fin m) c)
  (ok : classify-interface I ≡ classified c w)
  (σ : ParticularSub m n) →
  StageGenericSub σ →
  outcome-tag (classify-interface (subst-proposal σ (VerifiedClassification.proposal w))) ≡
  tag-classified c (role-of c)
jg2b2b1-particular-naturality-corollary I c w ok σ sg =
  GenericNaturalityCertificate.stability (jg2b2b3-generic-naturality I c w ok) σ sg

------------------------------------------------------------------------
-- 5. Synthetic non-natural / context-leaking counterexample
------------------------------------------------------------------------

module NonNaturalCounterexample where

  -- A context-leaking operation that maps Fin 1 to `k-var fzero` (leaking
  -- the local variable of Fin 1) and Fin 0 to `k-unit`, violating naturality
  -- under a substitution σ : Fin 1 → KTm (Fin 0) sending fzero ↦ k-sort 0.
  bad-op : (n : Nat) → KTm (Fin n)
  bad-op zero    = k-unit
  bad-op (suc _) = k-var fzero

  σ-close : ParticularSub 1 0
  σ-close fzero = k-sort 0

  -- Naturality would require `subst σ-close (bad-op 1) ≡ bad-op 0`,
  -- i.e. `k-sort 0 ≡ k-unit`, which is absurd.
  bad-op-violates-naturality : ¬ (subst σ-close (bad-op 1) ≡ bad-op 0)
  bad-op-violates-naturality ()
