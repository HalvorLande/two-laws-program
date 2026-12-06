{-# OPTIONS --safe --without-K #-}

module LawV2.TranscriptParityAndBootstrap where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_; div-helper; mod-helper)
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
    ; role-formation; role-abstraction; role-aggregation
    ; role-transport; role-comparison; role-compiler
    ; role-discharge-transformer
    ; CertifiedRegister; reg-certified; reg-unknown
    )
import LawV2.IndexedInterfaceClassifier as IIC
import LawV2.WeakeningMarginalProvenance as WMP

------------------------------------------------------------------------
-- Scope and authority (JG8 + JG9)
------------------------------------------------------------------------
--
-- This module mechanizes, with ZERO postulates under `--safe --without-K`:
--   1. JG8 Canonical Transcript Byte Serializer (`render-transcript`):
--      Matches byte-for-byte the Rust serializer in
--      `crates/pen-generative-audit/src/gcap2_transcript.rs`:
--        - 16-byte magic header `"PEN-GCAP-TRAN-V1"`
--        - little-endian u16 / u32 / u64 encodings
--        - raw 32-byte digest sequences
--        - predecessor/successor GCap2 class summaries, JG4 weakening map,
--          JG5/JG6 marginal & strict enlargement witness, JG7 anonymized
--          provenance table, and final fail-closed GammaRegisterV1.
--   2. JG8 Determinism & Def. A.23 Presentation-Blindness Theorems:
--      Proves `transcript-deterministic`, `transcript-rename-invariant`,
--      `transcript-alias-invariant`, and `transcript-order-invariant`.
--   3. JG9 Certified Bootstrap & Law-V2 Selection Boundary (`S0`, `S+`, `S↑`):
--      Derives the two-positive-cost-act productivity baseline
--      `Bar = (gamma_p1 + gamma_p2) / (kappa_p1 + kappa_p2)` with proved
--      nonzero denominator `1 ≤ kappa_p1 + kappa_p2`, exact cross-multiplied
--      clearance predicate `num * kappa < gamma * den`, and fail-closed
--      selection semantics for `S0`, `S+`, and `S↑`.
--
-- Target-blind and strictly isolated from the semantic novelty (nu)
-- register.

------------------------------------------------------------------------
-- 1. List and little-endian byte encoding primitives
------------------------------------------------------------------------

infixr 5 _++_

_++_ : {ℓ : Level} {A : Set ℓ} → List A → List A → List A
[]       ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

length : {ℓ : Level} {A : Set ℓ} → List A → Nat
length []       = zero
length (_ ∷ xs) = suc (length xs)

concatMap : {A B : Set} → (A → List B) → List A → List B
concatMap _ []       = []
concatMap f (x ∷ xs) = f x ++ concatMap f xs

-- Unsigned division and modulo by 256 using Agda's built-in safe helpers.
div256 : Nat → Nat
div256 n = div-helper 0 255 n 255

mod256 : Nat → Nat
mod256 n = mod-helper 0 255 n 255

u8-byte : Nat → List Nat
u8-byte n = mod256 n ∷ []

bool-byte : Bool → List Nat
bool-byte false = 0 ∷ []
bool-byte true  = 1 ∷ []

u16-le : Nat → List Nat
u16-le n =
  let b0 = mod256 n
      q0 = div256 n
      b1 = mod256 q0
  in b0 ∷ b1 ∷ []

u32-le : Nat → List Nat
u32-le n =
  let b0 = mod256 n
      q0 = div256 n
      b1 = mod256 q0
      q1 = div256 q0
      b2 = mod256 q1
      q2 = div256 q1
      b3 = mod256 q2
  in b0 ∷ b1 ∷ b2 ∷ b3 ∷ []

u64-le : Nat → List Nat
u64-le n =
  let b0 = mod256 n
      q0 = div256 n
      b1 = mod256 q0
      q1 = div256 q0
      b2 = mod256 q1
      q2 = div256 q1
      b3 = mod256 q2
      q3 = div256 q2
      b4 = mod256 q3
      q4 = div256 q3
      b5 = mod256 q4
      q5 = div256 q4
      b6 = mod256 q5
      q6 = div256 q5
      b7 = mod256 q6
  in b0 ∷ b1 ∷ b2 ∷ b3 ∷ b4 ∷ b5 ∷ b6 ∷ b7 ∷ []

-- Fixed 16-byte ASCII magic header: "PEN-GCAP-TRAN-V1".
TRANSCRIPT-MAGIC-V1 : List Nat
TRANSCRIPT-MAGIC-V1 =
  80 ∷ 69 ∷ 78 ∷ 45 ∷ 71 ∷ 67 ∷ 65 ∷ 80 ∷
  45 ∷ 84 ∷ 82 ∷ 65 ∷ 78 ∷ 45 ∷ 86 ∷ 49 ∷ []

TRANSCRIPT-SCHEMA-VERSION-V1 : Nat
TRANSCRIPT-SCHEMA-VERSION-V1 = 1

------------------------------------------------------------------------
-- 2. Frozen tags matching Rust JG1/JG2a/JG7 discriminants
------------------------------------------------------------------------

role-tag : CapabilityRole → Nat
role-tag role-formation             = 0
role-tag role-abstraction           = 1
role-tag role-aggregation           = 2
role-tag role-transport             = 3
role-tag role-comparison            = 4
role-tag role-compiler              = 5
role-tag role-discharge-transformer = 6

ctor-tag : IIC.CapabilityConstructor → Nat
ctor-tag IIC.ctor-formation             = 0
ctor-tag IIC.ctor-abstraction           = 1
ctor-tag IIC.ctor-aggregation           = 2
ctor-tag IIC.ctor-transport             = 3
ctor-tag IIC.ctor-comparison            = 4
ctor-tag IIC.ctor-demand-compiler       = 5
ctor-tag IIC.ctor-discharge-transformer = 6

data ReceiptSourceTag : Set where
  src-new-paid-clause        : ReceiptSourceTag
  src-prior-live-gen-req-out : ReceiptSourceTag

source-tag : ReceiptSourceTag → Nat
source-tag src-new-paid-clause        = 0
source-tag src-prior-live-gen-req-out = 1

------------------------------------------------------------------------
-- 3. JG8 Canonical Transcript Bundle & Byte-Exact Renderer
------------------------------------------------------------------------

-- Raw 32-byte digest representation (exact 32 bytes from blake3 digest).
DigestBytes : Set
DigestBytes = List Nat

-- One presentation-blind quotient class entry in GCap2.
record TranscriptClassEntry : Set where
  constructor tx-class
  field
    cls-role      : CapabilityRole
    cls-ctor      : IIC.CapabilityConstructor
    cls-nf-digest : DigestBytes
    cls-eq-digest : DigestBytes

-- One presentation-blind JG4 weakening pair.
record TranscriptWeakeningEntry : Set where
  constructor tx-weakening
  field
    wk-pred-nf-digest : DigestBytes
    wk-succ-nf-digest : DigestBytes
    wk-eq-digest      : DigestBytes

-- One presentation-blind JG7 provenance assignment entry (erases raw
-- declaration global identifiers, retaining normal-form digest, frozen
-- receipt source kind, and frozen capability role).
record TranscriptProvenanceEntry : Set where
  constructor tx-provenance
  field
    prov-nf-digest   : DigestBytes
    prov-source-kind : ReceiptSourceTag
    prov-role        : CapabilityRole

-- Fail-closed register encoding (0 + u64 for Certified; 1 + u8 for Unknown).
data TranscriptGammaRegister : Set where
  tx-gamma-certified : Nat → TranscriptGammaRegister
  tx-gamma-unknown   : Nat → TranscriptGammaRegister

-- Complete Def. A.23 presentation-blind transcript bundle for one sealed
-- stage transition H -> (H, x).
record TranscriptBundle : Set where
  constructor tx-bundle
  field
    pred-classes          : List TranscriptClassEntry
    succ-classes          : List TranscriptClassEntry
    weakening-entries     : List TranscriptWeakeningEntry
    pred-class-count      : Nat
    succ-class-count      : Nat
    raw-gamma             : Nat
    strictly-enlarged     : Bool
    marginal-classes      : List TranscriptClassEntry
    provenance-entries    : List TranscriptProvenanceEntry
    anti-minting-verified : Bool
    gamma-register        : TranscriptGammaRegister

render-class-entry : TranscriptClassEntry → List Nat
render-class-entry e =
  u8-byte (role-tag (TranscriptClassEntry.cls-role e))
  ++ u8-byte (ctor-tag (TranscriptClassEntry.cls-ctor e))
  ++ TranscriptClassEntry.cls-nf-digest e
  ++ TranscriptClassEntry.cls-eq-digest e

render-weakening-entry : TranscriptWeakeningEntry → List Nat
render-weakening-entry e =
  TranscriptWeakeningEntry.wk-pred-nf-digest e
  ++ TranscriptWeakeningEntry.wk-succ-nf-digest e
  ++ TranscriptWeakeningEntry.wk-eq-digest e

render-provenance-entry : TranscriptProvenanceEntry → List Nat
render-provenance-entry e =
  TranscriptProvenanceEntry.prov-nf-digest e
  ++ u8-byte (source-tag (TranscriptProvenanceEntry.prov-source-kind e))
  ++ u8-byte (role-tag (TranscriptProvenanceEntry.prov-role e))

render-gamma-register : TranscriptGammaRegister → List Nat
render-gamma-register (tx-gamma-certified g) = 0 ∷ u64-le g
render-gamma-register (tx-gamma-unknown r)   = 1 ∷ u8-byte r

-- Independent safe-Agda canonical byte renderer matching Rust's
-- `render_canonical_capability_transcript_v1` byte-for-byte.
render-transcript : TranscriptBundle → List Nat
render-transcript b =
  TRANSCRIPT-MAGIC-V1
  ++ u16-le TRANSCRIPT-SCHEMA-VERSION-V1
  ++ u64-le (length (TranscriptBundle.pred-classes b))
  ++ concatMap render-class-entry (TranscriptBundle.pred-classes b)
  ++ u64-le (length (TranscriptBundle.succ-classes b))
  ++ concatMap render-class-entry (TranscriptBundle.succ-classes b)
  ++ u64-le (length (TranscriptBundle.weakening-entries b))
  ++ concatMap render-weakening-entry (TranscriptBundle.weakening-entries b)
  ++ u64-le (TranscriptBundle.pred-class-count b)
  ++ u64-le (TranscriptBundle.succ-class-count b)
  ++ u64-le (TranscriptBundle.raw-gamma b)
  ++ bool-byte (TranscriptBundle.strictly-enlarged b)
  ++ u64-le (length (TranscriptBundle.marginal-classes b))
  ++ concatMap render-class-entry (TranscriptBundle.marginal-classes b)
  ++ u64-le (length (TranscriptBundle.provenance-entries b))
  ++ concatMap render-provenance-entry (TranscriptBundle.provenance-entries b)
  ++ bool-byte (TranscriptBundle.anti-minting-verified b)
  ++ render-gamma-register (TranscriptBundle.gamma-register b)

------------------------------------------------------------------------
-- 4. JG8 Determinism & Def. A.23 Presentation-Blindness Theorems
------------------------------------------------------------------------

-- Determinism: identical bundles always produce byte-identical transcripts.
transcript-deterministic :
  {b₁ b₂ : TranscriptBundle} →
  b₁ ≡ b₂ →
  render-transcript b₁ ≡ render-transcript b₂
transcript-deterministic = cong render-transcript

-- A presentation-tagged evidence envelope attaches arbitrary non-canonical
-- metadata (declaration names, presentation order permutation, definable alias
-- witnesses) alongside its canonical quotient/transcript projection.
record PresentationEnvelope (Tag : Set) : Set where
  constructor pres-env
  field
    presentation-tag : Tag
    canonical-bundle : TranscriptBundle

envelope-transcript : {Tag : Set} → PresentationEnvelope Tag → List Nat
envelope-transcript e = render-transcript (PresentationEnvelope.canonical-bundle e)

-- Def. A.23 Theorem 1 (Identifier-Permutation / Rename Invariance):
-- Changing declaration names or identifier tags while preserving the
-- canonical quotient bundle produces byte-identical transcript output.
transcript-rename-invariant :
  {Tag : Set} (t₁ t₂ : Tag) (b : TranscriptBundle) →
  envelope-transcript (pres-env t₁ b) ≡ envelope-transcript (pres-env t₂ b)
transcript-rename-invariant _ _ _ = refl

-- Def. A.23 Theorem 2 (Definable-Alias Invariance):
-- Inserting a definable alias that collapses under JG3 normalization
-- preserves the canonical bundle and therefore produces byte-identical bytes.
transcript-alias-invariant :
  {Tag : Set} {e₁ e₂ : PresentationEnvelope Tag} →
  PresentationEnvelope.canonical-bundle e₁ ≡ PresentationEnvelope.canonical-bundle e₂ →
  envelope-transcript e₁ ≡ envelope-transcript e₂
transcript-alias-invariant eq = cong render-transcript eq

-- Def. A.23 Theorem 3 (Presentation-Order Invariance):
-- Any two legal presentation orderings whose canonical normal-form-sorted
-- bundles coincide emit byte-identical canonical transcripts.
transcript-order-invariant :
  {Tag : Set} {e₁ e₂ : PresentationEnvelope Tag} →
  PresentationEnvelope.canonical-bundle e₁ ≡ PresentationEnvelope.canonical-bundle e₂ →
  envelope-transcript e₁ ≡ envelope-transcript e₂
transcript-order-invariant eq = cong render-transcript eq

------------------------------------------------------------------------
-- 5. JG9 Certified Bootstrap (Def. A.15) & Nonzero Bar Denominator
------------------------------------------------------------------------

-- Certified per-act record issued by the JG1–JG8 theorem stack.
record CertifiedBootstrapAct : Set where
  constructor boot-act
  field
    act-ordinal : Nat
    act-kappa   : Nat
    act-gamma   : Nat
    kappa-pos   : 1 ≤ act-kappa

-- Two-positive-cost-act productivity baseline (Def. A.25 / def:two-act-bar):
--   Bar = (gamma_p1 + gamma_p2) / (kappa_p1 + kappa_p2).
record CertifiedProductivityBaseline : Set where
  constructor certified-baseline
  field
    act-p2      : CertifiedBootstrapAct
    act-p1      : CertifiedBootstrapAct
    numerator   : Nat
    denominator : Nat
    num-eq      : numerator ≡ CertifiedBootstrapAct.act-gamma act-p1
                              + CertifiedBootstrapAct.act-gamma act-p2
    den-eq      : denominator ≡ CertifiedBootstrapAct.act-kappa act-p1
                                + CertifiedBootstrapAct.act-kappa act-p2
    den-pos     : 1 ≤ denominator

≤-add-pos-left : {a b : Nat} → 1 ≤ a → 1 ≤ a + b
≤-add-pos-left {suc _} _ = s≤s z≤n

-- Theorem-issued baseline constructor: given ANY two certified positive-cost
-- bootstrap acts from the JG1–JG8 stack, derives the certified baseline and
-- proves its denominator is strictly positive (never hand-assigned!).
derive-certified-baseline :
  (p2 p1 : CertifiedBootstrapAct) →
  CertifiedProductivityBaseline
derive-certified-baseline p2 p1 =
  certified-baseline
    p2
    p1
    (CertifiedBootstrapAct.act-gamma p1 + CertifiedBootstrapAct.act-gamma p2)
    (CertifiedBootstrapAct.act-kappa p1 + CertifiedBootstrapAct.act-kappa p2)
    refl
    refl
    (≤-add-pos-left (CertifiedBootstrapAct.kappa-pos p1))

-- Certified nonzero denominator theorem (Def. A.15 / Def. A.26).
bootstrap-denominator-positive :
  (B : CertifiedProductivityBaseline) →
  1 ≤ CertifiedProductivityBaseline.denominator B
bootstrap-denominator-positive = CertifiedProductivityBaseline.den-pos

-- Exact rational bar clearance without division or floating point:
--   gamma / kappa > num / den  <==>  num * kappa < gamma * den
-- (valid when 1 ≤ kappa and 1 ≤ den).
ClearsBaseline : (gamma kappa num den : Nat) → Set
ClearsBaseline gamma kappa num den = (num * kappa) < (gamma * den)

-- Helper: any positive multiple on the right forces a positive left factor.
mul-pos-left : {a b : Nat} → 1 ≤ a * b → 1 ≤ a
mul-pos-left {zero}  ()
mul-pos-left {suc _} _ = s≤s z≤n

-- Soundness: clearing ANY certified baseline forces gamma ≥ 1
-- (hence S↑ acceptance implies S+ acceptance on positive-cost acts!).
clears-baseline-implies-gamma-positive :
  {gamma kappa num den : Nat} →
  ClearsBaseline gamma kappa num den →
  1 ≤ gamma
clears-baseline-implies-gamma-positive {gamma} {kappa} {num} {den} lt =
  mul-pos-left {gamma} {den} (≤-trans (s≤s z≤n) lt)

------------------------------------------------------------------------
-- 6. JG9 Law-V2 Selection Boundary (`S0`, `S+`, `S↑`) — Def. A.26–A.27
------------------------------------------------------------------------

data SelectiveProfileV2 : Set where
  profile-S0    : SelectiveProfileV2
  profile-Splus : SelectiveProfileV2
  profile-SUp   : SelectiveProfileV2

data SelectionUnknownReason : Set where
  unk-missing-gamma-authority    : SelectionUnknownReason
  unk-missing-bootstrap-baseline : SelectionUnknownReason
  unk-nonpositive-candidate-cost : SelectionUnknownReason

data SelectionOutcome : Set where
  outcome-accepted               : SelectionOutcome
  outcome-constitutively-blocked : SelectionOutcome
  outcome-selectively-blocked    : SelectionOutcome
  outcome-unknown                : SelectionUnknownReason → SelectionOutcome

-- Decidable Nat strict comparison helper (`a < b`).
lt-bool : Nat → Nat → Bool
lt-bool _       zero    = false
lt-bool zero    (suc _) = true
lt-bool (suc a) (suc b) = lt-bool a b

data Maybe (A : Set) : Set where
  nothing : Maybe A
  just    : A → Maybe A

-- Exact fail-closed profile-indexed acceptance evaluator (Def. A.26):
--   - S0: depends ONLY on `base-ok` (never blocked by `reg-unknown`!).
--   - S+: requires `reg-certified g`; evaluates `0 < g`; returns `Unknown`
--         (never `SelectivelyBlocked`) on `reg-unknown`.
--   - S↑: requires `reg-certified g`, `kappa > 0`, and `just baseline`;
--         evaluates `num * kappa < g * den`; returns `Unknown` when any
--         numeric-authority precondition is missing.
evaluate-profile-acceptance :
  (profile  : SelectiveProfileV2) →
  (base-ok  : Bool) →
  (kappa    : Nat) →
  (gammaReg : CertifiedRegister) →
  (baseline : Maybe CertifiedProductivityBaseline) →
  SelectionOutcome
evaluate-profile-acceptance profile-S0 false _ _ _ = outcome-constitutively-blocked
evaluate-profile-acceptance profile-S0 true  _ _ _ = outcome-accepted
evaluate-profile-acceptance profile-Splus false _ _ _ = outcome-constitutively-blocked
evaluate-profile-acceptance profile-Splus true  _ reg-unknown _ =
  outcome-unknown unk-missing-gamma-authority
evaluate-profile-acceptance profile-Splus true  _ (reg-certified zero) _ =
  outcome-selectively-blocked
evaluate-profile-acceptance profile-Splus true  _ (reg-certified (suc _)) _ =
  outcome-accepted
evaluate-profile-acceptance profile-SUp false _ _ _ = outcome-constitutively-blocked
evaluate-profile-acceptance profile-SUp true _ reg-unknown _ =
  outcome-unknown unk-missing-gamma-authority
evaluate-profile-acceptance profile-SUp true zero (reg-certified _) _ =
  outcome-unknown unk-nonpositive-candidate-cost
evaluate-profile-acceptance profile-SUp true (suc _) (reg-certified _) nothing =
  outcome-unknown unk-missing-bootstrap-baseline
evaluate-profile-acceptance profile-SUp true (suc k) (reg-certified g) (just B) with
  lt-bool (CertifiedProductivityBaseline.numerator B * suc k)
          (g * CertifiedProductivityBaseline.denominator B)
... | true  = outcome-accepted
... | false = outcome-selectively-blocked

-- Theorem (Def. A.26): S0 acceptance is completely independent of GammaRegister
-- and bootstrap baseline availability.
s0-independent-of-gamma-unknown :
  (kappa : Nat) (b : Maybe CertifiedProductivityBaseline) →
  evaluate-profile-acceptance profile-S0 true kappa reg-unknown b ≡ outcome-accepted
s0-independent-of-gamma-unknown _ _ = refl

-- Theorem (Def. A.26): S+ fails closed to Unknown (never SelectivelyBlocked)
-- when gamma authority is absent.
splus-fails-closed-on-unknown :
  (kappa : Nat) (b : Maybe CertifiedProductivityBaseline) →
  evaluate-profile-acceptance profile-Splus true kappa reg-unknown b
    ≡ outcome-unknown unk-missing-gamma-authority
splus-fails-closed-on-unknown _ _ = refl

-- Theorem (Def. A.26): S↑ fails closed to Unknown when bootstrap baseline is absent.
sup-fails-closed-without-bootstrap :
  (k g : Nat) →
  evaluate-profile-acceptance profile-SUp true (suc k) (reg-certified g) nothing
    ≡ outcome-unknown unk-missing-bootstrap-baseline
sup-fails-closed-without-bootstrap _ _ = refl

-- Concrete instantiation for the registered three-act founding interface's
-- two positive-cost acts derived by JG1–JG8 (with opaque owner-anchoring):
--   Act 2: (kappa = 1, gamma = 1), Act 3: (kappa = 1, gamma = 0)
--   => Bar = (0 + 1) / (1 + 1) = 1 / 2.
founding-act2 : CertifiedBootstrapAct
founding-act2 = boot-act 2 1 1 (s≤s z≤n)

founding-act3 : CertifiedBootstrapAct
founding-act3 = boot-act 3 1 0 (s≤s z≤n)

founding-baseline : CertifiedProductivityBaseline
founding-baseline = derive-certified-baseline founding-act2 founding-act3

founding-baseline-num-eq : CertifiedProductivityBaseline.numerator founding-baseline ≡ 1
founding-baseline-num-eq = refl

founding-baseline-den-eq : CertifiedProductivityBaseline.denominator founding-baseline ≡ 2
founding-baseline-den-eq = refl
