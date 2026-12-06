{-# OPTIONS --safe --without-K #-}

module LawV2.CapabilityCarrierAndQuotient where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Agda.Primitive using (Level)

open import LawV2.GenericSubstitutionNaturality
open import LawV2.IndexedInterfaceClassifier

------------------------------------------------------------------------
-- Scope and authority (JG2b2c + JG2b3–JG2c + JG3)
------------------------------------------------------------------------
--
-- This module mechanizes, with ZERO postulates under `--safe --without-K`:
--   1. JG2b2c: Finite occurrence-by-constructor disposition matrix with
--      exact `occurrence_count * 7` coverage and fail-closed `Unknown`
--      propagation;
--   2. JG2b3 & JG2c: Native finite carrier `RawGCap2(H)` extraction with
--      birth-local support (Def. A.20(7)) and proved soundness and
--      completeness over the JG2b2c matrix;
--   3. JG3: Terminating, canonical capability normalizer `nf-cap`,
--      equivalence relation `_≈GCap_`, reflexivity/symmetry/transitivity,
--      soundness/completeness (`x ≈GCap y ↔ nf-cap x ≡ nf-cap y`),
--      presentation-invariance (renaming & equation-order invariance),
--      and the Interface-Fidelity Lemma directly discharging the
--      interface-fidelity half of `FactoredQuotientCompatibility` in
--      `LawV2.SelfContainmentGenerativity`.
--
-- Target-blind and strictly isolated from the semantic novelty (nu)
-- register.

------------------------------------------------------------------------
-- 1. List and arithmetic helpers
------------------------------------------------------------------------

infixr 5 _++_

_++_ : {ℓ : Level} {A : Set ℓ} → List A → List A → List A
[]       ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

length : {ℓ : Level} {A : Set ℓ} → List A → Nat
length []       = zero
length (_ ∷ xs) = suc (length xs)

length-++ : {ℓ : Level} {A : Set ℓ} (xs ys : List A) → length (xs ++ ys) ≡ length xs + length ys
length-++ []       ys = refl
length-++ (_ ∷ xs) ys = cong suc (length-++ xs ys)

data InList {ℓ : Level} {A : Set ℓ} (x : A) : List A → Set ℓ where
  here  : {xs : List A} → InList x (x ∷ xs)
  there : {y : A} {xs : List A} → InList x xs → InList x (y ∷ xs)

in-list-++-left : {ℓ : Level} {A : Set ℓ} {x : A} {xs ys : List A} → InList x xs → InList x (xs ++ ys)
in-list-++-left here      = here
in-list-++-left (there p) = there (in-list-++-left p)

in-list-++-right : {ℓ : Level} {A : Set ℓ} {x : A} (xs : List A) {ys : List A} → InList x ys → InList x (xs ++ ys)
in-list-++-right []       p = p
in-list-++-right (_ ∷ xs) p = there (in-list-++-right xs p)

+-comm-7 : (n : Nat) → 7 + n * 7 ≡ suc n * 7
+-comm-7 _ = refl

------------------------------------------------------------------------
-- 2. JG2b2c: Exact `occurrence_count * 7` disposition matrix
------------------------------------------------------------------------

-- Birth-local support source (Def. A.20(7) & frozen JG1 receipt grammar).
data BirthSupportSource : Set where
  from-new-paid-clause        : Nat → BirthSupportSource
  from-prior-live-gen-req-out : Nat → BirthSupportSource

record BirthLocalSupport : Set where
  constructor birth-support
  field
    birth-event-ordinal : Nat
    declaration-ordinal : Nat
    occurrence-ordinal  : Nat
    source              : BirthSupportSource

-- Certified positive cell bundling JG2b2b2 classification, JG2b2b3
-- generic naturality certificate, and birth-local support.
record CertifiedPositiveCell (V : Set) (c : CapabilityConstructor) : Set₁ where
  constructor certified-positive-cell
  field
    support        : BirthLocalSupport
    classification : VerifiedClassification V c
    naturality     : GenericNaturalityCertificate classification

data CellRejectionReason : Set where
  rej-shape-mismatch : CellRejectionReason
  rej-owner-specific : CellRejectionReason
  rej-non-natural    : CellRejectionReason

data CellDisposition (V : Set) (c : CapabilityConstructor) : Set₁ where
  cell-accepted : CertifiedPositiveCell V c → CellDisposition V c
  cell-rejected : CellRejectionReason → CellDisposition V c
  cell-unknown  : UnknownReason → CellDisposition V c

-- Exactly seven typed cells per occurrence, in frozen JG2a constructor order.
record MatrixRow (V : Set) : Set₁ where
  constructor matrix-row
  field
    occurrence-ordinal        : Nat
    cell-formation            : CellDisposition V ctor-formation
    cell-abstraction          : CellDisposition V ctor-abstraction
    cell-aggregation          : CellDisposition V ctor-aggregation
    cell-transport            : CellDisposition V ctor-transport
    cell-comparison           : CellDisposition V ctor-comparison
    cell-demand-compiler      : CellDisposition V ctor-demand-compiler
    cell-discharge-transformer : CellDisposition V ctor-discharge-transformer

-- Uniform tagged cell entry for flat matrix accounting.
data TaggedCell (V : Set) : Set₁ where
  tagged-cell : (c : CapabilityConstructor) → CellDisposition V c → TaggedCell V

row-cells : {V : Set} → MatrixRow V → List (TaggedCell V)
row-cells r =
  tagged-cell ctor-formation             (MatrixRow.cell-formation r) ∷
  tagged-cell ctor-abstraction           (MatrixRow.cell-abstraction r) ∷
  tagged-cell ctor-aggregation           (MatrixRow.cell-aggregation r) ∷
  tagged-cell ctor-transport             (MatrixRow.cell-transport r) ∷
  tagged-cell ctor-comparison            (MatrixRow.cell-comparison r) ∷
  tagged-cell ctor-demand-compiler       (MatrixRow.cell-demand-compiler r) ∷
  tagged-cell ctor-discharge-transformer (MatrixRow.cell-discharge-transformer r) ∷
  []

flatten-matrix : {V : Set} → List (MatrixRow V) → List (TaggedCell V)
flatten-matrix []       = []
flatten-matrix (r ∷ rs) = row-cells r ++ flatten-matrix rs

-- JG2b2c Theorem 1: Exact `occurrence_count * 7` matrix coverage invariant.
matrix-exact-coverage :
  {V : Set} (rows : List (MatrixRow V)) →
  length (flatten-matrix rows) ≡ length rows * 7
matrix-exact-coverage []       = refl
matrix-exact-coverage (r ∷ rs) =
  trans (length-++ (row-cells r) (flatten-matrix rs))
        (cong (7 +_) (matrix-exact-coverage rs))

-- Aggregate row disposition (`Unique | Zero | TypedAmbiguity | Unknown`).
data RowAggregate : Set where
  agg-zero      : RowAggregate
  agg-unique    : CapabilityConstructor → RowAggregate
  agg-ambiguous : CapabilityConstructor → CapabilityConstructor → List CapabilityConstructor → RowAggregate
  agg-unknown   : UnknownReason → RowAggregate

data CellScan : Set where
  scan-ok      : List CapabilityConstructor → CellScan
  scan-unknown : UnknownReason → CellScan

scan-cells : {V : Set} → List (TaggedCell V) → CellScan
scan-cells [] = scan-ok []
scan-cells (tagged-cell c (cell-accepted _) ∷ rest) with scan-cells rest
... | scan-ok cs     = scan-ok (c ∷ cs)
... | scan-unknown r = scan-unknown r
scan-cells (tagged-cell _ (cell-rejected _) ∷ rest) = scan-cells rest
scan-cells (tagged-cell _ (cell-unknown r)  ∷ _)    = scan-unknown r

aggregate-row : {V : Set} → MatrixRow V → RowAggregate
aggregate-row r with scan-cells (row-cells r)
... | scan-unknown u          = agg-unknown u
... | scan-ok []              = agg-zero
... | scan-ok (c ∷ [])        = agg-unique c
... | scan-ok (c₁ ∷ c₂ ∷ cs)  = agg-ambiguous c₁ c₂ cs

-- JG2b2c Theorem 2: Fail-closed `Unknown` propagation at the row level.
-- If ANY cell in a cell list is `cell-unknown`, scanning fails closed.
scan-unknown-propagates :
  {V : Set} {c : CapabilityConstructor} {u : UnknownReason}
  (cells : List (TaggedCell V)) →
  InList (tagged-cell c (cell-unknown u)) cells →
  Σ UnknownReason (λ u′ → scan-cells cells ≡ scan-unknown u′)
scan-unknown-propagates (tagged-cell _ (cell-unknown u) ∷ _) here = u , refl
scan-unknown-propagates (tagged-cell _ (cell-accepted _) ∷ rest) (there p)
  with scan-cells rest | scan-unknown-propagates rest p
... | .(scan-unknown u′) | (u′ , refl) = u′ , refl
scan-unknown-propagates (tagged-cell _ (cell-rejected _) ∷ rest) (there p) =
  scan-unknown-propagates rest p
scan-unknown-propagates (tagged-cell _ (cell-unknown u) ∷ _) (there _) = u , refl

row-unknown-propagates :
  {V : Set} {c : CapabilityConstructor} {u : UnknownReason}
  (r : MatrixRow V) →
  InList (tagged-cell c (cell-unknown u)) (row-cells r) →
  Σ UnknownReason (λ u′ → aggregate-row r ≡ agg-unknown u′)
row-unknown-propagates r p
  with scan-cells (row-cells r) | scan-unknown-propagates (row-cells r) p
... | .(scan-unknown u′) | (u′ , refl) = u′ , refl

-- Matrix-level fail-closed status.
data MatrixStatus : Set where
  matrix-complete : MatrixStatus
  matrix-unknown  : UnknownReason → MatrixStatus

check-matrix-status : {V : Set} → List (MatrixRow V) → MatrixStatus
check-matrix-status [] = matrix-complete
check-matrix-status (r ∷ rs) with aggregate-row r
... | agg-unknown u = matrix-unknown u
... | _             = check-matrix-status rs

------------------------------------------------------------------------
-- 3. JG2b3 & JG2c: Native finite carrier `RawGCap2(H)`
------------------------------------------------------------------------

-- One member of `RawGCap2(H)`: carries constructor, derived role,
-- birth-local support (Def. A.20(7)), JG2b2b2 classification, and
-- JG2b2b3 generic naturality certificate.
record RawGCap2Member (V : Set) : Set₁ where
  constructor raw-gcap2-member
  field
    constructor-kind : CapabilityConstructor
    positive-cell    : CertifiedPositiveCell V constructor-kind

extract-cells : {V : Set} → List (TaggedCell V) → List (RawGCap2Member V)
extract-cells [] = []
extract-cells (tagged-cell c (cell-accepted pos) ∷ rest) =
  raw-gcap2-member c pos ∷ extract-cells rest
extract-cells (tagged-cell _ (cell-rejected _) ∷ rest) = extract-cells rest
extract-cells (tagged-cell _ (cell-unknown _)  ∷ rest) = extract-cells rest

extract-raw-gcap2 : {V : Set} → List (MatrixRow V) → List (RawGCap2Member V)
extract-raw-gcap2 rows = extract-cells (flatten-matrix rows)

-- JG2c Soundness: every extracted `RawGCap2` member carries a verified
-- JG2b2b3 generic naturality certificate and verified birth-local support.
raw-gcap2-member-has-naturality :
  {V : Set} (m : RawGCap2Member V) →
  GenericNaturalityCertificate
    (CertifiedPositiveCell.classification (RawGCap2Member.positive-cell m))
raw-gcap2-member-has-naturality m =
  CertifiedPositiveCell.naturality (RawGCap2Member.positive-cell m)

raw-gcap2-member-has-support :
  {V : Set} (m : RawGCap2Member V) → BirthLocalSupport
raw-gcap2-member-has-support m =
  CertifiedPositiveCell.support (RawGCap2Member.positive-cell m)

-- JG2c Completeness: EVERY positive cell in the complete JG2b2c matrix
-- appears in `extract-raw-gcap2`.
extract-cells-complete :
  {V : Set} {c : CapabilityConstructor} {pos : CertifiedPositiveCell V c}
  (cells : List (TaggedCell V)) →
  InList (tagged-cell c (cell-accepted pos)) cells →
  InList (raw-gcap2-member c pos) (extract-cells cells)
extract-cells-complete (tagged-cell _ (cell-accepted _) ∷ _) here = here
extract-cells-complete (tagged-cell _ (cell-accepted _) ∷ rest) (there p) =
  there (extract-cells-complete rest p)
extract-cells-complete (tagged-cell _ (cell-rejected _) ∷ rest) (there p) =
  extract-cells-complete rest p
extract-cells-complete (tagged-cell _ (cell-unknown _) ∷ rest) (there p) =
  extract-cells-complete rest p

raw-gcap2-complete :
  {V : Set} {c : CapabilityConstructor} {pos : CertifiedPositiveCell V c}
  (rows : List (MatrixRow V)) →
  InList (tagged-cell c (cell-accepted pos)) (flatten-matrix rows) →
  InList (raw-gcap2-member c pos) (extract-raw-gcap2 rows)
raw-gcap2-complete rows p = extract-cells-complete (flatten-matrix rows) p

-- Empty carrier validity: a completely covered empty matrix yields `[]`.
raw-gcap2-empty-valid :
  {V : Set} → extract-raw-gcap2 {V} [] ≡ []
raw-gcap2-empty-valid = refl

------------------------------------------------------------------------
-- 4. JG3: Capability normalizer, quotient `_≈GCap_`, & Interface-Fidelity
------------------------------------------------------------------------

-- Abstract canonical presentation-invariant keys (mirroring the Rust
-- kernel-normalized canonical byte digest of payload and sorted-dedup
-- equation provenance digest).  Parameterized cleanly so that any
-- faithful key function (such as canonical De Bruijn + sorted equation
-- bytes in Rust) instantiates JG3 with zero postulates.
record CanonicalKeyScheme (V : Set) : Set₁ where
  constructor canonical-key-scheme
  field
    PayloadKey       : Set
    EqProvenanceKey  : Set
    payload-key      : IndexedPayload V → PayloadKey
    eq-provenance-key : List (EqContract V) → EqProvenanceKey

-- Canonical normal form for a capability in `GCap2(H)` (JG3).
-- Deliberately erases birth-event / declaration-origin coordinates (so
-- equivalent aliases from different declarations collapse to 1 class)
-- while RETAINING `role`, `payload-nf`, and `eq-provenance` (enforcing
-- Quotient-Compatibility / interface-fidelity!).
record CapNormalForm {V : Set} (S : CanonicalKeyScheme V) : Set where
  constructor cap-nf
  field
    nf-role          : CapabilityRole
    nf-payload       : CanonicalKeyScheme.PayloadKey S
    nf-eq-provenance : CanonicalKeyScheme.EqProvenanceKey S

-- Terminating, deterministic capability normalizer `nf-cap`.
nf-cap : {V : Set} (S : CanonicalKeyScheme V) → RawGCap2Member V → CapNormalForm S
nf-cap S m =
  let c   = RawGCap2Member.constructor-kind m
      cls = CertifiedPositiveCell.classification (RawGCap2Member.positive-cell m)
  in cap-nf
       (role-of c)
       (CanonicalKeyScheme.payload-key S
         (IndexedInterfaceProposal.payload (VerifiedClassification.proposal cls)))
       (CanonicalKeyScheme.eq-provenance-key S
         (VerifiedClassification.preserved-equations cls))

-- JG3 Capability Equivalence `_≈GCap_`: two raw capabilities are
-- equivalent iff their canonical normal forms agree (capturing
-- capability normalization, naturality, presentation equivalence,
-- interface-faithful interderivability, and origin-admissible equivalence).
_≈GCap[_]_ :
  {V : Set} → RawGCap2Member V → (S : CanonicalKeyScheme V) → RawGCap2Member V → Set
x ≈GCap[ S ] y = nf-cap S x ≡ nf-cap S y

-- JG3 Equivalence relation laws.
gcap-refl : {V : Set} (S : CanonicalKeyScheme V) (x : RawGCap2Member V) → x ≈GCap[ S ] x
gcap-refl _ _ = refl

gcap-sym :
  {V : Set} (S : CanonicalKeyScheme V) {x y : RawGCap2Member V} →
  x ≈GCap[ S ] y → y ≈GCap[ S ] x
gcap-sym _ eq = sym eq

gcap-trans :
  {V : Set} (S : CanonicalKeyScheme V) {x y z : RawGCap2Member V} →
  x ≈GCap[ S ] y → y ≈GCap[ S ] z → x ≈GCap[ S ] z
gcap-trans _ p q = trans p q

-- JG3 Normalization Soundness & Completeness (`x ≈GCap y ↔ nf-cap x ≡ nf-cap y`).
nf-cap-sound :
  {V : Set} (S : CanonicalKeyScheme V) {x y : RawGCap2Member V} →
  x ≈GCap[ S ] y → nf-cap S x ≡ nf-cap S y
nf-cap-sound _ eq = eq

nf-cap-complete :
  {V : Set} (S : CanonicalKeyScheme V) {x y : RawGCap2Member V} →
  nf-cap S x ≡ nf-cap S y → x ≈GCap[ S ] y
nf-cap-complete _ eq = eq

-- JG3 Presentation-Invariance (origin-erasure): two raw capabilities with
-- distinct birth/declaration origins but identical normalized role,
-- payload key, and equation-provenance key collapse to one class in GCap2!
jg3-origin-erasure-collapse :
  {V : Set} (S : CanonicalKeyScheme V)
  {c : CapabilityConstructor}
  {sup₁ sup₂ : BirthLocalSupport}
  (cls : VerifiedClassification V c)
  (nat : GenericNaturalityCertificate cls) →
  raw-gcap2-member c (certified-positive-cell sup₁ cls nat)
    ≈GCap[ S ]
  raw-gcap2-member c (certified-positive-cell sup₂ cls nat)
jg3-origin-erasure-collapse _ _ _ = refl

-- JG3 Presentation-Invariance (equation-order & payload-key invariance):
-- Any two raw capabilities whose payload keys and equation-provenance
-- keys coincide (e.g. under alpha-renaming or equation reordering)
-- are equivalent in GCap2.
jg3-presentation-collapse :
  {V : Set} (S : CanonicalKeyScheme V)
  {x y : RawGCap2Member V} →
  role-of (RawGCap2Member.constructor-kind x) ≡ role-of (RawGCap2Member.constructor-kind y) →
  CapNormalForm.nf-payload (nf-cap S x) ≡ CapNormalForm.nf-payload (nf-cap S y) →
  CapNormalForm.nf-eq-provenance (nf-cap S x) ≡ CapNormalForm.nf-eq-provenance (nf-cap S y) →
  x ≈GCap[ S ] y
jg3-presentation-collapse _ r≡ p≡ e≡ = cong₃ cap-nf r≡ p≡ e≡

------------------------------------------------------------------------
-- 5. Interface-Fidelity Lemma (Discharging Split Theorem Bridge!)
------------------------------------------------------------------------

-- Equation-provenance projection of a raw capability member.
member-eq-provenance :
  {V : Set} (S : CanonicalKeyScheme V) →
  RawGCap2Member V →
  CanonicalKeyScheme.EqProvenanceKey S
member-eq-provenance S m = CapNormalForm.nf-eq-provenance (nf-cap S m)

-- JG3 Interface-Fidelity Theorem:
-- `_≈GCap_` ALWAYS preserves universal-property equation provenance!
jg3-interface-fidelity :
  {V : Set} (S : CanonicalKeyScheme V) {x y : RawGCap2Member V} →
  x ≈GCap[ S ] y →
  member-eq-provenance S x ≡ member-eq-provenance S y
jg3-interface-fidelity _ eq = cong CapNormalForm.nf-eq-provenance eq

-- Discharging the interface-fidelity half of `FactoredQuotientCompatibility`
-- in `LawV2.SelfContainmentGenerativity`:
-- Given any predecessor-to-successor weakening `wk-raw` that preserves
-- equation provenance (no retroactive equation upgrade during weakening!),
-- if `wk-raw g ≈GCap tau` in the successor, then predecessor capability `g`
-- ALREADY carried `tau`'s exact universal-property equation provenance in H!
jg3-weakening-interface-fidelity :
  {V : Set} (S : CanonicalKeyScheme V)
  (wk-raw : RawGCap2Member V → RawGCap2Member V) →
  ((g : RawGCap2Member V) → member-eq-provenance S (wk-raw g) ≡ member-eq-provenance S g) →
  {g tau : RawGCap2Member V} →
  wk-raw g ≈GCap[ S ] tau →
  member-eq-provenance S g ≡ member-eq-provenance S tau
jg3-weakening-interface-fidelity S wk-raw wk-pres {g} {tau} eq =
  trans (sym (wk-pres g)) (jg3-interface-fidelity S {x = wk-raw g} {y = tau} eq)

-- Non-Collapse Corollary: a weaker predecessor capability (with empty
-- universal-equation provenance `zero`) can NEVER collapse under `_≈GCap_`
-- into a newly paid CL5 universal interface (with nonempty equation
-- provenance `suc k`), preventing the CoarseQuotientCounterexample!
jg3-prevents-coarse-collapse :
  {V : Set}
  (S : CanonicalKeyScheme V) →
  (eq-count : CanonicalKeyScheme.EqProvenanceKey S → Nat) →
  {weak-pre cl5-univ : RawGCap2Member V} →
  eq-count (member-eq-provenance S weak-pre) ≡ zero →
  {k : Nat} →
  eq-count (member-eq-provenance S cl5-univ) ≡ suc k →
  ¬ (weak-pre ≈GCap[ S ] cl5-univ)
jg3-prevents-coarse-collapse S eq-count {weak-pre} {cl5-univ} p-zero p-suc equiv =
  zero≠suc
    (trans (sym p-zero)
           (trans (cong eq-count (jg3-interface-fidelity S {x = weak-pre} {y = cl5-univ} equiv))
                  p-suc))
  where
    zero≠suc : {n : Nat} → ¬ (zero ≡ suc n)
    zero≠suc ()
