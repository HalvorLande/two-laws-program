{-# OPTIONS --safe --without-K #-}

module LawV2.SelfContainmentGenerativity where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)

------------------------------------------------------------------------
-- Scope, authority, and fail-closed boundary
------------------------------------------------------------------------
--
-- This module mechanizes the abstract/modular relationship between
-- Law V2 (Constructive Coherence with CL5 + Grounded Actualization, S0)
-- and positive generative-capacity gain (gamma > 0, S+).
--
-- Authority note (fail-closed discipline):
--   Production Phase JG (JG2b2b2..JG9) and adopted CL5 contextual
--   internalization are not yet closed in the Rust verifier; live numeric
--   gamma therefore remains Unknown in production.  Accordingly, this
--   module proves:
--
--   (Part A) The CL5 Strict-Enlargement Theorem relative to an explicit,
--            machine-visible bridge record (`CL5CapabilityBridge`) that
--            isolates Universal-Interface Realization and
--            Quotient-Compatibility;
--   (Sharpness) A finite countermodel proving Quotient-Compatibility is
--            load-bearing (cannot be dropped without tightening the
--            capability quotient);
--   (Part B) A reachable two-step C_iface-only Sterile-Discharge
--            Countermodel where Accept_S0 holds, gamma = 0, and
--            Accept_S+ fails (proving the sharp Split Theorem between
--            CL5-active stages and owner-specific C_iface-only stages);
--   (Part C) Explicit finite models for all four (nu, gamma) quadrants,
--            including the (nu = 0, gamma > 0) integrative quadrant,
--            verified directly through the Part A theorem to confirm
--            zero dependence on nu > 0.
--
-- Target-blindness: zero stage names, zero step counts, zero archived
-- novelty values, and zero postulates.

------------------------------------------------------------------------
-- 1. Constructive logic and finite-cardinality primitives
------------------------------------------------------------------------

data ⊥ : Set where

⊥-elim : {A : Set} → ⊥ → A
⊥-elim ()

¬_ : Set → Set
¬ A = A → ⊥

record ⊤ : Set where
  constructor tt

infixr 4 _⊎_
data _⊎_ (A B : Set) : Set where
  inl : A → A ⊎ B
  inr : B → A ⊎ B

infixr 5 _×_
record _×_ (A B : Set) : Set where
  constructor _,_
  field
    proj₁ : A
    proj₂ : B

sym : {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

trans : {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

cong : {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

subst : {A : Set} (P : A → Set) {x y : A} → x ≡ y → P x → P y
subst P refl px = px

infix 4 _≤_
data _≤_ : Nat → Nat → Set where
  z≤n : {n : Nat} → zero ≤ n
  s≤s : {m n : Nat} → m ≤ n → suc m ≤ suc n

_<_ : Nat → Nat → Set
m < n = suc m ≤ n

≤-refl : {n : Nat} → n ≤ n
≤-refl {zero}  = z≤n
≤-refl {suc n} = s≤s ≤-refl

≤-trans : {m n p : Nat} → m ≤ n → n ≤ p → m ≤ p
≤-trans z≤n       _         = z≤n
≤-trans (s≤s m≤n) (s≤s n≤p) = s≤s (≤-trans m≤n n≤p)

data Fin : Nat → Set where
  fzero : {n : Nat} → Fin (suc n)
  fsuc  : {n : Nat} → Fin n → Fin (suc n)

fin-zero-elim : {A : Set} → Fin zero → A
fin-zero-elim ()

fzero≠fsuc : {n : Nat} {x : Fin n} → ¬ (fzero ≡ fsuc x)
fzero≠fsuc ()

fsuc-inj : {n : Nat} {x y : Fin n} → fsuc x ≡ fsuc y → x ≡ y
fsuc-inj refl = refl

Injective : {A B : Set} → (A → B) → Set
Injective f = ∀ {x y} → f x ≡ f y → x ≡ y

record Iso (A B : Set) : Set where
  constructor iso
  field
    to      : A → B
    from    : B → A
    to-from : (b : B) → to (from b) ≡ b
    from-to : (a : A) → from (to a) ≡ a

iso-to-inj : {A B : Set} (e : Iso A B) → Injective (Iso.to e)
iso-to-inj e {x} {y} eq =
  trans (sym (Iso.from-to e x))
        (trans (cong (Iso.from e) eq) (Iso.from-to e y))

iso-from-inj : {A B : Set} (e : Iso A B) → Injective (Iso.from e)
iso-from-inj e {x} {y} eq =
  trans (sym (Iso.to-from e x))
        (trans (cong (Iso.to e) eq) (Iso.to-from e y))

inhabited-fin-positive : {n : Nat} → Fin n → 1 ≤ n
inhabited-fin-positive {suc _} _ = s≤s z≤n

inhabited-fin-suc : {n : Nat} → Fin n → Σ Nat (λ k → n ≡ suc k)
inhabited-fin-suc {suc k} _ = k , refl

-- Pigeonhole / finite injection monotonicity: Fin m ↪ Fin n implies m ≤ n.
punchOut : {n : Nat} (i j : Fin (suc n)) → ¬ (i ≡ j) → Fin n
punchOut {zero}  fzero    fzero    neq = ⊥-elim (neq refl)
punchOut {suc _} fzero    fzero    neq = ⊥-elim (neq refl)
punchOut {suc _} fzero    (fsuc j) _   = j
punchOut {suc _} (fsuc _) fzero    _   = fzero
punchOut {suc _} (fsuc i) (fsuc j) neq =
  fsuc (punchOut i j (λ eq → neq (cong fsuc eq)))

punchOut-inj :
  {n : Nat} {i j k : Fin (suc n)}
  {neqj : ¬ (i ≡ j)} {neqk : ¬ (i ≡ k)} →
  punchOut i j neqj ≡ punchOut i k neqk →
  j ≡ k
punchOut-inj {zero}  {fzero}  {fzero}  {_}      {neqj} {_}    _ = ⊥-elim (neqj refl)
punchOut-inj {suc _} {fzero}  {fzero}  {_}      {neqj} {_}    _ = ⊥-elim (neqj refl)
punchOut-inj {suc _} {fzero}  {fsuc _} {fzero}  {_}    {neqk} _ = ⊥-elim (neqk refl)
punchOut-inj {suc _} {fzero}  {fsuc j} {fsuc k} eq = cong fsuc eq
punchOut-inj {suc _} {fsuc _} {fzero}  {fzero}  _ = refl
punchOut-inj {suc _} {fsuc _} {fzero}  {fsuc _} ()
punchOut-inj {suc _} {fsuc _} {fsuc _} {fzero}  ()
punchOut-inj {suc _} {fsuc i} {fsuc j} {fsuc k} eq =
  cong fsuc (punchOut-inj {i = i} {j = j} {k = k} (fsuc-inj eq))

fin-inj-le : {m n : Nat} (f : Fin m → Fin n) → Injective f → m ≤ n
fin-inj-le {zero}  {_}     _ _   = z≤n
fin-inj-le {suc _} {zero}  f _   = fin-zero-elim (f fzero)
fin-inj-le {suc m} {suc n} f inj = s≤s (fin-inj-le g g-inj)
  where
    g : Fin m → Fin n
    g x = punchOut (f fzero) (f (fsuc x)) (λ eq → fzero≠fsuc (inj eq))

    g-inj : Injective g
    g-inj {x} {y} eq = fsuc-inj (inj (punchOut-inj {i = f fzero} eq))

-- If wk : Fin m ↪ Fin n is injective and y : Fin n is outside im(wk),
-- then m < n (strict cardinality enlargement).
strict-enlargement-fin :
  {m n : Nat}
  (wk : Fin m → Fin n) →
  Injective wk →
  (y : Fin n) →
  ((x : Fin m) → ¬ (wk x ≡ y)) →
  m < n
strict-enlargement-fin {m} {n} wk wk-inj y not-in-im =
  fin-inj-le wk+ wk+-inj
  where
    wk+ : Fin (suc m) → Fin n
    wk+ fzero    = y
    wk+ (fsuc x) = wk x

    wk+-inj : Injective wk+
    wk+-inj {fzero}  {fzero}  _  = refl
    wk+-inj {fzero}  {fsuc x} eq = ⊥-elim (not-in-im x (sym eq))
    wk+-inj {fsuc x} {fzero}  eq = ⊥-elim (not-in-im x eq)
    wk+-inj {fsuc x} {fsuc z} eq = cong fsuc (wk-inj eq)

------------------------------------------------------------------------
-- 2. Frozen Law V2 & Phase JG vocabularies (Appendix A & JG1)
------------------------------------------------------------------------

-- The seven frozen generative-capability roles R_cap (Def A.20 & JG1).
data CapabilityRole : Set where
  role-formation             : CapabilityRole
  role-abstraction           : CapabilityRole
  role-aggregation           : CapabilityRole
  role-transport             : CapabilityRole
  role-comparison            : CapabilityRole
  role-compiler              : CapabilityRole
  role-discharge-transformer : CapabilityRole

-- Exact decomposition of activated clauses C_M(a) = C_iface(a) ∪ C_ctx(a)
-- (Def A.10).
data ActivationKind : Set where
  c-iface : ActivationKind
  c-ctx   : ActivationKind

-- Polarities of contextual internalization CI_H(pi_A) (Def A.9).
data ContextPolarity : Set where
  pol-left  : ContextPolarity   -- Sigma_A ⊣ pi_A^*
  pol-right : ContextPolarity   -- pi_A^* ⊣ Pi_A

-- Proof-bearing dispositions (Def A.10).
data Disposition (Deriv Underiv Unk : Set) : Set where
  disp-derivable   : Deriv   → Disposition Deriv Underiv Unk
  disp-underivable : Underiv → Disposition Deriv Underiv Unk
  disp-unknown     : Unk     → Disposition Deriv Underiv Unk

-- Fail-closed certified numeric register (Def A.21).
data CertifiedRegister : Set where
  reg-certified : Nat → CertifiedRegister
  reg-unknown   : CertifiedRegister

data SelectiveProfile : Set where
  profile-S0    : SelectiveProfile
  profile-Splus : SelectiveProfile

------------------------------------------------------------------------
-- 3. Modular interface for guarded step, Phase JG, and CL5 bridge
------------------------------------------------------------------------

-- A guarded step interface captures the complete disposition census at H,
-- the candidate x, its paid clauses K_H(x), total discharge, and
-- demand-connection (Defs A.7–A.14, A.26).
record GuardedStep : Set₁ where
  field
    Clause       : Set
    IsPaid       : Clause → Set
    Obligation   : Set
    obl-kind     : Obligation → ActivationKind
    DerivableInB : Obligation → Set
    UnderivInB   : Obligation → Set
    -- Soundness of the complete disposition census: no obligation is both
    -- derivable and certified-underivable in B_H.
    disp-disjoint : (o : Obligation) → DerivableInB o → UnderivInB o → ⊥

    -- Constitutive admissibility CL_H(x) (CL1–CL5).
    CL-admissible : Set

    -- Typed discharge proofs in the counterfactual successor I-hat(H, x).
    DischargeProof : Obligation → Set
    UsesClause     : {o : Obligation} → DischargeProof o → Clause → Set

    -- Clause conservativity: a discharge proof using zero newly paid
    -- clauses reduces to a derivation in the predecessor basis B_H.
    unpaid-discharge-in-B :
      {o : Obligation} (p : DischargeProof o) →
      ((k : Clause) → UsesClause p k → ¬ IsPaid k) →
      DerivableInB o

-- Total discharge (Def A.13): every live (certified-underivable) obligation
-- receives a jointly checked discharge proof.
TotalDischarge : (G : GuardedStep) → Set
TotalDischarge G =
  (o : GuardedStep.Obligation G) →
  GuardedStep.UnderivInB G o →
  GuardedStep.DischargeProof G o

-- Demand-connection (Def A.14): every newly paid clause lies in the
-- backward dependency closure of some live obligation's discharge proof.
DemandConnected : (G : GuardedStep) → TotalDischarge G → Set
DemandConnected G d =
  (k : GuardedStep.Clause G) →
  GuardedStep.IsPaid G k →
  Σ (GuardedStep.Obligation G) (λ o →
    Σ (GuardedStep.UnderivInB G o) (λ u →
      GuardedStep.UsesClause G (d o u) k))

-- Common S0 acceptance base (Def A.26): guarded (nonempty live debt),
-- CL-admissible, total discharge, and demand-connected.
record AcceptS0 (G : GuardedStep) : Set where
  constructor accept-S0
  field
    live-obl         : GuardedStep.Obligation G
    live-underiv     : GuardedStep.UnderivInB G live-obl
    cl-ok            : GuardedStep.CL-admissible G
    total-discharge  : TotalDischarge G
    demand-connected : DemandConnected G total-discharge

-- Lemma (Def A.20 clause 7 / positive cost): any discharge of a
-- certified-underivable obligation cannot avoid newly paid clauses.
underivable-discharge-requires-paid-clause :
  (G : GuardedStep)
  {o : GuardedStep.Obligation G}
  (u : GuardedStep.UnderivInB G o)
  (p : GuardedStep.DischargeProof G o) →
  ¬ ((k : GuardedStep.Clause G) →
     GuardedStep.UsesClause G p k →
     ¬ GuardedStep.IsPaid G k)
underivable-discharge-requires-paid-clause G {o} u p all-unpaid =
  GuardedStep.disp-disjoint G o
    (GuardedStep.unpaid-discharge-in-B G p all-unpaid)
    u

-- Exact finite cardinality specification for the marginal capability set
-- GenCapMarg2(H; x) = GCap2(I-hat(H, x)) \ im(wk), formulated without
-- needing function extensionality on negative membership proofs.
record MarginalCount
       (GCapBefore GCapAfter : Set)
       (wk : GCapBefore → GCapAfter)
       (gamma : Nat) : Set where
  constructor marginal-count
  field
    to-fin      : (c : GCapAfter) → ((b : GCapBefore) → ¬ (wk b ≡ c)) → Fin gamma
    from-fin    : Fin gamma → GCapAfter
    from-not-in : (i : Fin gamma) (b : GCapBefore) → ¬ (wk b ≡ from-fin i)
    to-from     : (i : Fin gamma)
                  (p : (b : GCapBefore) → ¬ (wk b ≡ from-fin i)) →
                  to-fin (from-fin i) p ≡ i
    from-to     : (c : GCapAfter)
                  (p : (b : GCapBefore) → ¬ (wk b ≡ c)) →
                  from-fin (to-fin c p) ≡ c

-- Certified Phase JG capability audit at (H, x) (Defs A.20–A.21).
-- Deliberately omits all semantic-novelty (nu) structure: gamma is an
-- independent register.
record CertifiedPhaseJG : Set₁ where
  field
    RawGCapBefore   : Set
    RawGCapAfter    : Set
    _≈Before_       : RawGCapBefore → RawGCapBefore → Set
    _≈After_        : RawGCapAfter  → RawGCapAfter  → Set
    wk-raw          : RawGCapBefore → RawGCapAfter

    -- Quotient carriers GCap2(H) and GCap2(I-hat(H, x)).
    GCapBefore      : Set
    GCapAfter       : Set
    qBefore         : RawGCapBefore → GCapBefore
    qAfter          : RawGCapAfter  → GCapAfter
    qBefore-surj    : (b : GCapBefore) → Σ RawGCapBefore (λ g → qBefore g ≡ b)
    qAfter-sound    : ∀ {a b} → a ≈After b → qAfter a ≡ qAfter b
    qAfter-complete : ∀ {a b} → qAfter a ≡ qAfter b → a ≈After b

    -- Injective weakening wk^{GCap}_x : GCap2(H) ↪ GCap2(I-hat(H, x)).
    wk              : GCapBefore → GCapAfter
    wk-inj          : Injective wk
    wk-comm         : (g : RawGCapBefore) → wk (qBefore g) ≡ qAfter (wk-raw g)

    -- Exact finite cardinalities of GCap2(H), GCap2(I-hat(H, x)), and
    -- GenCapMarg2(H; x).
    nBefore         : Nat
    nAfter          : Nat
    gamma           : Nat
    countBefore     : Iso GCapBefore (Fin nBefore)
    countAfter      : Iso GCapAfter  (Fin nAfter)
    countMarg       : MarginalCount GCapBefore GCapAfter wk gamma

  NotInWeakeningImage : GCapAfter → Set
  NotInWeakeningImage c = (b : GCapBefore) → ¬ (wk b ≡ c)

  GenCapMarg : Set
  GenCapMarg = Σ GCapAfter NotInWeakeningImage

-- Profile S+ acceptance (Def A.26) when Phase JG is certified.
record AcceptSPlus (G : GuardedStep) (J : CertifiedPhaseJG) : Set where
  constructor accept-Splus
  field
    s0-ok          : AcceptS0 G
    gamma-positive : 1 ≤ CertifiedPhaseJG.gamma J

-- Explicit, machine-visible trust boundary connecting CL5 (Defs A.7–A.9)
-- to Phase JG (Defs A.20–A.21).
--
-- Two exact bridge premises are isolated here:
--   1. Universal-Interface Capability Realization (`tau-role`, `tau-cap`):
--      the universal interface U_m extracted from a total discharge of a
--      live C_ctx obligation induces a well-typed raw capability
--      derivation tau(U_m) in RawGCap2(I-hat(H, x)) landing in one of the
--      seven frozen roles R_cap (clauses 1–4, 6, 8 of Def A.20; clause 7
--      follows from `underivable-discharge-requires-paid-clause`).
--   2. Quotient-Compatibility (`quotient-compatibility`):
--      if wk-raw g ≈After tau(U_m) for some predecessor raw capability g,
--      then g already represents m / derives that CL5 obligation in B_H.
record CL5CapabilityBridge (G : GuardedStep) (J : CertifiedPhaseJG) : Set where
  constructor cl5-bridge
  field
    tau-role :
      (o : GuardedStep.Obligation G) →
      GuardedStep.obl-kind G o ≡ c-ctx →
      GuardedStep.UnderivInB G o →
      GuardedStep.DischargeProof G o →
      CapabilityRole

    tau-cap :
      (o : GuardedStep.Obligation G) →
      GuardedStep.obl-kind G o ≡ c-ctx →
      GuardedStep.UnderivInB G o →
      GuardedStep.DischargeProof G o →
      CertifiedPhaseJG.RawGCapAfter J

    quotient-compatibility :
      (o : GuardedStep.Obligation G) →
      (is-ctx : GuardedStep.obl-kind G o ≡ c-ctx) →
      (u : GuardedStep.UnderivInB G o) →
      (p : GuardedStep.DischargeProof G o) →
      (g : CertifiedPhaseJG.RawGCapBefore J) →
      CertifiedPhaseJG._≈After_ J
        (CertifiedPhaseJG.wk-raw J g)
        (tau-cap o is-ctx u p) →
      GuardedStep.DerivableInB G o

-- Factored derivation of Quotient-Compatibility from two finer invariants:
--   (a) Interface-Fidelity of ≈^{GCap} and wk-raw: equating wk-raw(g) with
--       tau(U_m) in I-hat(H, x) implies g already carries the universal
--       interface of o in H;
--   (b) Representation-Soundness: carrying that universal interface in H
--       yields a derivation of o in B_H.
record FactoredQuotientCompatibility
       (G : GuardedStep)
       (J : CertifiedPhaseJG)
       (tau-cap :
         (o : GuardedStep.Obligation G) →
         GuardedStep.obl-kind G o ≡ c-ctx →
         GuardedStep.UnderivInB G o →
         GuardedStep.DischargeProof G o →
         CertifiedPhaseJG.RawGCapAfter J) : Set₁ where
  field
    HasUniversalInBefore :
      CertifiedPhaseJG.RawGCapBefore J →
      GuardedStep.Obligation G →
      Set
    interface-fidelity :
      (o : GuardedStep.Obligation G)
      (is-ctx : GuardedStep.obl-kind G o ≡ c-ctx)
      (u : GuardedStep.UnderivInB G o)
      (p : GuardedStep.DischargeProof G o)
      (g : CertifiedPhaseJG.RawGCapBefore J) →
      CertifiedPhaseJG._≈After_ J
        (CertifiedPhaseJG.wk-raw J g)
        (tau-cap o is-ctx u p) →
      HasUniversalInBefore g o
    representation-soundness :
      {o : GuardedStep.Obligation G}
      {g : CertifiedPhaseJG.RawGCapBefore J} →
      HasUniversalInBefore g o →
      GuardedStep.DerivableInB G o

derive-quotient-compatibility :
  {G : GuardedStep} {J : CertifiedPhaseJG}
  {tau-cap :
    (o : GuardedStep.Obligation G) →
    GuardedStep.obl-kind G o ≡ c-ctx →
    GuardedStep.UnderivInB G o →
    GuardedStep.DischargeProof G o →
    CertifiedPhaseJG.RawGCapAfter J} →
  FactoredQuotientCompatibility G J tau-cap →
  (o : GuardedStep.Obligation G)
  (is-ctx : GuardedStep.obl-kind G o ≡ c-ctx)
  (u : GuardedStep.UnderivInB G o)
  (p : GuardedStep.DischargeProof G o)
  (g : CertifiedPhaseJG.RawGCapBefore J) →
  CertifiedPhaseJG._≈After_ J
    (CertifiedPhaseJG.wk-raw J g)
    (tau-cap o is-ctx u p) →
  GuardedStep.DerivableInB G o
derive-quotient-compatibility F o is-ctx u p g eq =
  FactoredQuotientCompatibility.representation-soundness F
    (FactoredQuotientCompatibility.interface-fidelity F o is-ctx u p g eq)

------------------------------------------------------------------------
-- 4. Part A: The CL5 Strict-Enlargement Theorem
------------------------------------------------------------------------

-- Witness that O(H) ∩ C_ctx(H) is nonempty.
record LiveCL5Debt (G : GuardedStep) : Set where
  constructor live-cl5
  field
    obl     : GuardedStep.Obligation G
    is-ctx  : GuardedStep.obl-kind G obl ≡ c-ctx
    underiv : GuardedStep.UnderivInB G obl

-- Load-bearing reflection lemma: [tau(U_m)] is strictly outside im(wk).
cl5-tau-not-in-weakening-image :
  (G : GuardedStep)
  (J : CertifiedPhaseJG)
  (B : CL5CapabilityBridge G J)
  (s0 : AcceptS0 G)
  (cl5 : LiveCL5Debt G) →
  CertifiedPhaseJG.NotInWeakeningImage J
    (CertifiedPhaseJG.qAfter J
      (CL5CapabilityBridge.tau-cap B
        (LiveCL5Debt.obl cl5)
        (LiveCL5Debt.is-ctx cl5)
        (LiveCL5Debt.underiv cl5)
        (AcceptS0.total-discharge s0
          (LiveCL5Debt.obl cl5)
          (LiveCL5Debt.underiv cl5))))
cl5-tau-not-in-weakening-image G J B s0 cl5 b wk-b≡q-tau =
  GuardedStep.disp-disjoint G o deriv-o u
  where
    o = LiveCL5Debt.obl cl5
    is-ctx = LiveCL5Debt.is-ctx cl5
    u = LiveCL5Debt.underiv cl5
    p = AcceptS0.total-discharge s0 o u
    tau = CL5CapabilityBridge.tau-cap B o is-ctx u p

    g-pair = CertifiedPhaseJG.qBefore-surj J b
    g      = fst g-pair
    qg≡b   = snd g-pair

    q-wk-g≡q-tau :
      CertifiedPhaseJG.qAfter J (CertifiedPhaseJG.wk-raw J g) ≡
      CertifiedPhaseJG.qAfter J tau
    q-wk-g≡q-tau =
      trans (sym (CertifiedPhaseJG.wk-comm J g))
            (trans (cong (CertifiedPhaseJG.wk J) qg≡b) wk-b≡q-tau)

    wk-g≈tau : CertifiedPhaseJG._≈After_ J (CertifiedPhaseJG.wk-raw J g) tau
    wk-g≈tau = CertifiedPhaseJG.qAfter-complete J q-wk-g≡q-tau

    deriv-o : GuardedStep.DerivableInB G o
    deriv-o = CL5CapabilityBridge.quotient-compatibility B o is-ctx u p g wk-g≈tau

-- Extract an explicit inhabitant of GenCapMarg2(H; x).
cl5-marginal-witness :
  (G : GuardedStep)
  (J : CertifiedPhaseJG)
  (B : CL5CapabilityBridge G J)
  (s0 : AcceptS0 G)
  (cl5 : LiveCL5Debt G) →
  CertifiedPhaseJG.GenCapMarg J
cl5-marginal-witness G J B s0 cl5 =
  CertifiedPhaseJG.qAfter J
    (CL5CapabilityBridge.tau-cap B
      (LiveCL5Debt.obl cl5)
      (LiveCL5Debt.is-ctx cl5)
      (LiveCL5Debt.underiv cl5)
      (AcceptS0.total-discharge s0
        (LiveCL5Debt.obl cl5)
        (LiveCL5Debt.underiv cl5)))
  , cl5-tau-not-in-weakening-image G J B s0 cl5

-- Part A (Main Theorem 1): Live CL5 debt + S0 acceptance + CL5CapabilityBridge
-- forces gamma_H(x) >= 1 (positive generative gain).
cl5-forces-positive-gamma :
  (G : GuardedStep)
  (J : CertifiedPhaseJG)
  (B : CL5CapabilityBridge G J)
  (s0 : AcceptS0 G)
  (cl5 : LiveCL5Debt G) →
  1 ≤ CertifiedPhaseJG.gamma J
cl5-forces-positive-gamma G J B s0 cl5 =
  inhabited-fin-positive
    (MarginalCount.to-fin (CertifiedPhaseJG.countMarg J)
      (fst marg) (snd marg))
  where
    marg = cl5-marginal-witness G J B s0 cl5

-- Part A (Main Theorem 2): Strict enlargement of total capability carrier
-- cardinality: |GCap2(H)| < |GCap2(I-hat(H, x))|.
cl5-forces-strict-gcap-enlargement :
  (G : GuardedStep)
  (J : CertifiedPhaseJG)
  (B : CL5CapabilityBridge G J)
  (s0 : AcceptS0 G)
  (cl5 : LiveCL5Debt G) →
  CertifiedPhaseJG.nBefore J < CertifiedPhaseJG.nAfter J
cl5-forces-strict-gcap-enlargement G J B s0 cl5 =
  strict-enlargement-fin wk-fin wk-fin-inj y-fin y-not-in-im
  where
    cB = CertifiedPhaseJG.countBefore J
    cA = CertifiedPhaseJG.countAfter J

    wk-fin : Fin (CertifiedPhaseJG.nBefore J) → Fin (CertifiedPhaseJG.nAfter J)
    wk-fin i = Iso.to cA (CertifiedPhaseJG.wk J (Iso.from cB i))

    wk-fin-inj : Injective wk-fin
    wk-fin-inj eq =
      iso-from-inj cB
        (CertifiedPhaseJG.wk-inj J (iso-to-inj cA eq))

    marg = cl5-marginal-witness G J B s0 cl5
    y-fin : Fin (CertifiedPhaseJG.nAfter J)
    y-fin = Iso.to cA (fst marg)

    y-not-in-im : (i : Fin (CertifiedPhaseJG.nBefore J)) → ¬ (wk-fin i ≡ y-fin)
    y-not-in-im i eq = snd marg (Iso.from cB i) (iso-to-inj cA eq)

-- Part A (Corollary): On any CL5-active guarded stage satisfying
-- CL5CapabilityBridge, S0 acceptance forces S+ acceptance.
cl5-s0-implies-splus :
  (G : GuardedStep)
  (J : CertifiedPhaseJG)
  (B : CL5CapabilityBridge G J)
  (cl5 : LiveCL5Debt G) →
  AcceptS0 G →
  AcceptSPlus G J
cl5-s0-implies-splus G J B cl5 s0 =
  accept-Splus s0 (cl5-forces-positive-gamma G J B s0 cl5)

------------------------------------------------------------------------
-- 5. Sharpness of Quotient-Compatibility (Load-Bearing Check)
------------------------------------------------------------------------
--
-- We exhibit a finite model satisfying EVERY hypothesis of Part A EXCEPT
-- `quotient-compatibility`: a coarse capability quotient collapses the
-- newly universalized capability `raw-univ` into a weakened pre-existing
-- weaker capability `raw-pre-weak`.  In this model, O(H) ∩ C_ctx(H) ≠ ∅
-- and Accept_S0 holds, yet gamma = 0.  Hence Quotient-Compatibility is
-- genuinely necessary and cannot be dropped from the trust boundary.

module CoarseQuotientCounterexample where

  data CClause : Set where
    cl-univ-eq : CClause

  data CObl : Set where
    obl-ctx-op : CObl

  data CProof : CObl → Set where
    pf-ctx-op : CProof obl-ctx-op

  coarse-step : GuardedStep
  coarse-step = record
    { Clause        = CClause
    ; IsPaid        = λ _ → ⊤
    ; Obligation    = CObl
    ; obl-kind      = λ _ → c-ctx
    ; DerivableInB  = λ _ → ⊥
    ; UnderivInB    = λ _ → ⊤
    ; disp-disjoint = λ _ d _ → d
    ; CL-admissible = ⊤
    ; DischargeProof = CProof
    ; UsesClause    = λ _ _ → ⊤
    ; unpaid-discharge-in-B = λ p f → f cl-univ-eq tt tt
    }

  coarse-s0 : AcceptS0 coarse-step
  coarse-s0 = accept-S0 obl-ctx-op tt tt (λ { obl-ctx-op _ → pf-ctx-op })
                (λ _ _ → obl-ctx-op , tt , tt)

  coarse-cl5 : LiveCL5Debt coarse-step
  coarse-cl5 = live-cl5 obl-ctx-op refl tt

  data RawBefore : Set where
    raw-pre-weak : RawBefore

  data RawAfter : Set where
    raw-wk-pre : RawAfter
    raw-univ   : RawAfter

  -- Coarse quotient identifies raw-wk-pre and raw-univ in one class.
  coarse-jg : CertifiedPhaseJG
  coarse-jg = record
    { RawGCapBefore   = RawBefore
    ; RawGCapAfter    = RawAfter
    ; _≈Before_       = λ _ _ → ⊤
    ; _≈After_        = λ _ _ → ⊤
    ; wk-raw          = λ _ → raw-wk-pre
    ; GCapBefore      = ⊤
    ; GCapAfter       = ⊤
    ; qBefore         = λ _ → tt
    ; qAfter          = λ _ → tt
    ; qBefore-surj    = λ tt → raw-pre-weak , refl
    ; qAfter-sound    = λ _ → refl
    ; qAfter-complete = λ _ → tt
    ; wk              = λ tt → tt
    ; wk-inj          = λ { {tt} {tt} _ → refl }
    ; wk-comm         = λ _ → refl
    ; nBefore         = 1
    ; nAfter          = 1
    ; gamma           = 0
    ; countBefore     = iso (λ tt → fzero) (λ { fzero → tt })
                            (λ { fzero → refl }) (λ { tt → refl })
    ; countAfter      = iso (λ tt → fzero) (λ { fzero → tt })
                            (λ { fzero → refl }) (λ { tt → refl })
    ; countMarg       = marginal-count
                          (λ { tt not-in → ⊥-elim (not-in tt refl) })
                          fin-zero-elim
                          (λ i _ → fin-zero-elim i)
                          (λ i _ → fin-zero-elim i)
                          (λ { tt not-in → ⊥-elim (not-in tt refl) })
    }

  coarse-gamma-zero : CertifiedPhaseJG.gamma coarse-jg ≡ 0
  coarse-gamma-zero = refl

  coarse-splus-fails : ¬ AcceptSPlus coarse-step coarse-jg
  coarse-splus-fails (accept-Splus _ ())

  -- Consequently, no CL5CapabilityBridge can exist for this coarse
  -- quotient (specifically, Quotient-Compatibility is refuted).
  coarse-refutes-bridge : ¬ CL5CapabilityBridge coarse-step coarse-jg
  coarse-refutes-bridge B =
    coarse-splus-fails
      (cl5-s0-implies-splus coarse-step coarse-jg B coarse-cl5 coarse-s0)

------------------------------------------------------------------------
-- 6. Part B: Reachable Two-Step C_iface-Only Sterile-Discharge Countermodel
------------------------------------------------------------------------
--
-- We construct a reachable two-step guarded history H0 → H1 → H2:
--   * Step 1 (H0 → H1): CL5-active step internalizing an essential
--     abstraction operation (role-abstraction).  Accepted by BOTH S0 and
--     S+, with (nu = 1, gamma = 1), instantiating Part A!
--   * Step 2 (H1 → H2): Reached directly after Step 1 seals the universal
--     abstraction interface.  At H1, every exercised metalinguistic
--     operation is already publicly represented (O(H1) ∩ C_ctx(H1) = ∅),
--     and only an owner-specific C_iface elimination obligation for a
--     closed type former is live.  Its exact, demand-connected total
--     discharger introduces the owner-specific eliminator + computation
--     equation (kappa = 2).  Because an owner-specific eliminator fails
--     Def A.20(1) (stage-generic rather than owner-specific) and realizes
--     none of the seven frozen generic roles R_cap, GCap2 does not
--     enlarge: wk is a bijection on Fin 1, GenCapMarg is empty, gamma = 0,
--     nu = 1, Accept_S0 holds, and Accept_S+ FAILS (selectively blocked).

-- Optional, independent semantic-novelty sidecar (Def A.19).
-- Never referenced by Part A!
record SemanticSidecar : Set₁ where
  constructor semantic-sidecar
  field
    SemMarg  : Set
    nu       : Nat
    countSem : Iso SemMarg (Fin nu)

module ReachableTwoStepCountermodel where

  ----------------------------------------------------------------------
  -- Step 1 (H0 → H1): CL5-active step, quadrant (>0, >0), S0 & S+ pass
  ----------------------------------------------------------------------

  data S1Clause : Set where
    cl-abs-universal : S1Clause

  data S1Obl : Set where
    obl-ctx-abs : S1Obl

  data S1Proof : S1Obl → Set where
    pf-abs : S1Proof obl-ctx-abs

  step1-guarded : GuardedStep
  step1-guarded = record
    { Clause        = S1Clause
    ; IsPaid        = λ _ → ⊤
    ; Obligation    = S1Obl
    ; obl-kind      = λ _ → c-ctx
    ; DerivableInB  = λ _ → ⊥
    ; UnderivInB    = λ _ → ⊤
    ; disp-disjoint = λ _ d _ → d
    ; CL-admissible = ⊤
    ; DischargeProof = S1Proof
    ; UsesClause    = λ _ _ → ⊤
    ; unpaid-discharge-in-B = λ p f → f cl-abs-universal tt tt
    }

  step1-s0 : AcceptS0 step1-guarded
  step1-s0 = accept-S0 obl-ctx-abs tt tt (λ { obl-ctx-abs _ → pf-abs })
               (λ _ _ → obl-ctx-abs , tt , tt)

  step1-cl5 : LiveCL5Debt step1-guarded
  step1-cl5 = live-cl5 obl-ctx-abs refl tt

  data S1Cap : Set where
    cap-generic-abs : S1Cap

  step1-jg : CertifiedPhaseJG
  step1-jg = record
    { RawGCapBefore   = ⊥
    ; RawGCapAfter    = S1Cap
    ; _≈Before_       = λ { () _ }
    ; _≈After_        = λ _ _ → ⊤
    ; wk-raw          = ⊥-elim
    ; GCapBefore      = ⊥
    ; GCapAfter       = S1Cap
    ; qBefore         = λ x → x
    ; qAfter          = λ x → x
    ; qBefore-surj    = λ ()
    ; qAfter-sound    = λ { {cap-generic-abs} {cap-generic-abs} _ → refl }
    ; qAfter-complete = λ _ → tt
    ; wk              = ⊥-elim
    ; wk-inj          = λ { {()} }
    ; wk-comm         = λ ()
    ; nBefore         = 0
    ; nAfter          = 1
    ; gamma           = 1
    ; countBefore     = iso ⊥-elim fin-zero-elim (λ ()) (λ ())
    ; countAfter      = iso (λ { cap-generic-abs → fzero })
                            (λ { fzero → cap-generic-abs })
                            (λ { fzero → refl })
                            (λ { cap-generic-abs → refl })
    ; countMarg       = marginal-count
                          (λ _ _ → fzero)
                          (λ { fzero → cap-generic-abs })
                          (λ { fzero () })
                          (λ { fzero _ → refl })
                          (λ { cap-generic-abs _ → refl })
    }

  step1-bridge : CL5CapabilityBridge step1-guarded step1-jg
  step1-bridge = cl5-bridge
    (λ _ _ _ _ → role-abstraction)
    (λ _ _ _ _ → cap-generic-abs)
    (λ { _ _ _ _ () _ })

  step1-splus : AcceptSPlus step1-guarded step1-jg
  step1-splus = cl5-s0-implies-splus step1-guarded step1-jg step1-bridge step1-cl5 step1-s0

  step1-strict-enlargement : 0 < 1
  step1-strict-enlargement =
    cl5-forces-strict-gcap-enlargement step1-guarded step1-jg step1-bridge step1-s0 step1-cl5

  data S1SemMarg : Set where
    sem-abs-family : S1SemMarg

  step1-sem : SemanticSidecar
  step1-sem = semantic-sidecar S1SemMarg 1
    (iso (λ { sem-abs-family → fzero })
         (λ { fzero → sem-abs-family })
         (λ { fzero → refl })
         (λ { sem-abs-family → refl }))

  ----------------------------------------------------------------------
  -- Step 2 (H1 → H2): Reachable C_iface-only step, quadrant (>0, 0)
  -- S0 accepts, gamma = 0, S+ selectively blocks!
  ----------------------------------------------------------------------

  data S2Clause : Set where
    cl-owner-elim : S2Clause
    cl-owner-beta : S2Clause

  data S2Obl : Set where
    obl-ctx-abs-paid : S2Obl   -- already derivable in H1 after Step 1!
    obl-iface-use    : S2Obl   -- live owner-specific use obligation
    obl-iface-beta   : S2Obl   -- live owner-specific computation obligation

  s2-kind : S2Obl → ActivationKind
  s2-kind obl-ctx-abs-paid = c-ctx
  s2-kind obl-iface-use    = c-iface
  s2-kind obl-iface-beta   = c-iface

  S2Deriv : S2Obl → Set
  S2Deriv obl-ctx-abs-paid = ⊤
  S2Deriv obl-iface-use    = ⊥
  S2Deriv obl-iface-beta   = ⊥

  S2Underiv : S2Obl → Set
  S2Underiv obl-ctx-abs-paid = ⊥
  S2Underiv obl-iface-use    = ⊤
  S2Underiv obl-iface-beta   = ⊤

  s2-disjoint : (o : S2Obl) → S2Deriv o → S2Underiv o → ⊥
  s2-disjoint obl-ctx-abs-paid _ u = u
  s2-disjoint obl-iface-use    d _ = d
  s2-disjoint obl-iface-beta   d _ = d

  data S2Proof : S2Obl → Set where
    pf-iface-use  : S2Proof obl-iface-use
    pf-iface-beta : S2Proof obl-iface-beta

  S2Uses : {o : S2Obl} → S2Proof o → S2Clause → Set
  S2Uses pf-iface-use  cl-owner-elim = ⊤
  S2Uses pf-iface-use  cl-owner-beta = ⊥
  S2Uses pf-iface-beta cl-owner-elim = ⊤
  S2Uses pf-iface-beta cl-owner-beta = ⊤

  s2-unpaid : {o : S2Obl} (p : S2Proof o) →
              ((k : S2Clause) → S2Uses p k → ¬ ⊤) →
              S2Deriv o
  s2-unpaid pf-iface-use  f = f cl-owner-elim tt tt
  s2-unpaid pf-iface-beta f = f cl-owner-beta tt tt

  step2-guarded : GuardedStep
  step2-guarded = record
    { Clause        = S2Clause
    ; IsPaid        = λ _ → ⊤
    ; Obligation    = S2Obl
    ; obl-kind      = s2-kind
    ; DerivableInB  = S2Deriv
    ; UnderivInB    = S2Underiv
    ; disp-disjoint = s2-disjoint
    ; CL-admissible = ⊤
    ; DischargeProof = S2Proof
    ; UsesClause    = S2Uses
    ; unpaid-discharge-in-B = s2-unpaid
    }

  -- Proof that H1 has ZERO live CL5 debt (O(H1) ∩ C_ctx(H1) = ∅).
  step2-no-live-cl5-debt : ¬ LiveCL5Debt step2-guarded
  step2-no-live-cl5-debt (live-cl5 obl-ctx-abs-paid _ ())
  step2-no-live-cl5-debt (live-cl5 obl-iface-use    () _)
  step2-no-live-cl5-debt (live-cl5 obl-iface-beta   () _)

  s2-total : TotalDischarge step2-guarded
  s2-total obl-ctx-abs-paid ()
  s2-total obl-iface-use    tt = pf-iface-use
  s2-total obl-iface-beta   tt = pf-iface-beta

  s2-demand-connected : DemandConnected step2-guarded s2-total
  s2-demand-connected cl-owner-elim tt = obl-iface-use  , tt , tt
  s2-demand-connected cl-owner-beta tt = obl-iface-beta , tt , tt

  -- Step 2 is ACCEPTED by Law V2 (S0).
  step2-accept-S0 : AcceptS0 step2-guarded
  step2-accept-S0 =
    accept-S0 obl-iface-use tt tt s2-total s2-demand-connected

  -- GCap2(H1) = {cap-generic-abs} (inherited directly from Step 1's output!)
  -- and GCap2(H2) = {cap-generic-abs}: the owner-specific eliminator fails
  -- Def A.20(1) (stage-generic rather than owner-specific) and adds zero
  -- generic capabilities.
  step2-jg : CertifiedPhaseJG
  step2-jg = record
    { RawGCapBefore   = S1Cap
    ; RawGCapAfter    = S1Cap
    ; _≈Before_       = λ _ _ → ⊤
    ; _≈After_        = λ _ _ → ⊤
    ; wk-raw          = λ c → c
    ; GCapBefore      = S1Cap
    ; GCapAfter       = S1Cap
    ; qBefore         = λ c → c
    ; qAfter          = λ c → c
    ; qBefore-surj    = λ c → c , refl
    ; qAfter-sound    = λ { {cap-generic-abs} {cap-generic-abs} _ → refl }
    ; qAfter-complete = λ _ → tt
    ; wk              = λ c → c
    ; wk-inj          = λ eq → eq
    ; wk-comm         = λ _ → refl
    ; nBefore         = 1
    ; nAfter          = 1
    ; gamma           = 0
    ; countBefore     = iso (λ { cap-generic-abs → fzero })
                            (λ { fzero → cap-generic-abs })
                            (λ { fzero → refl })
                            (λ { cap-generic-abs → refl })
    ; countAfter      = iso (λ { cap-generic-abs → fzero })
                            (λ { fzero → cap-generic-abs })
                            (λ { fzero → refl })
                            (λ { cap-generic-abs → refl })
    ; countMarg       = marginal-count
                          (λ { cap-generic-abs not-in → ⊥-elim (not-in cap-generic-abs refl) })
                          fin-zero-elim
                          (λ i _ → fin-zero-elim i)
                          (λ i _ → fin-zero-elim i)
                          (λ { cap-generic-abs not-in → ⊥-elim (not-in cap-generic-abs refl) })
    }

  -- Explicit proof that Step 2 chains directly from Step 1's GCap2 carrier.
  step2-chains-from-step1 :
    CertifiedPhaseJG.GCapAfter step1-jg ≡ CertifiedPhaseJG.GCapBefore step2-jg
  step2-chains-from-step1 = refl

  step2-gamma-zero : CertifiedPhaseJG.gamma step2-jg ≡ 0
  step2-gamma-zero = refl

  step2-marg-empty : ¬ CertifiedPhaseJG.GenCapMarg step2-jg
  step2-marg-empty (cap-generic-abs , not-in) = not-in cap-generic-abs refl

  -- Step 2 is SELECTIVELY BLOCKED under S+.
  step2-blocked-Splus : ¬ AcceptSPlus step2-guarded step2-jg
  step2-blocked-Splus (accept-Splus _ ())

  -- Step 2 has positive semantic novelty (nu = 1, gamma = 0): quadrant (>0, 0).
  data S2SemMarg : Set where
    sem-owner-elim-family : S2SemMarg

  step2-sem : SemanticSidecar
  step2-sem = semantic-sidecar S2SemMarg 1
    (iso (λ { sem-owner-elim-family → fzero })
         (λ { fzero → sem-owner-elim-family })
         (λ { fzero → refl })
         (λ { sem-owner-elim-family → refl }))

  step2-quadrant-pos-zero :
    (SemanticSidecar.nu step2-sem ≡ 1) × (CertifiedPhaseJG.gamma step2-jg ≡ 0)
  step2-quadrant-pos-zero = refl , refl

------------------------------------------------------------------------
-- 7. Combined Split Theorem (S0 vs. S+)
------------------------------------------------------------------------

-- Packages the exact boundary between S0 and S+:
--   (1) On EVERY CL5-active guarded stage satisfying CL5CapabilityBridge,
--       AcceptS0 forces gamma >= 1 (hence AcceptSPlus);
--   (2) On a reachable C_iface-only guarded stage (reached directly after
--       a valid S0+S+ CL5 step), AcceptS0 holds while gamma = 0 and
--       AcceptSPlus fails.
record SplitTheoremStatement : Set₂ where
  constructor split-theorem
  field
    cl5-collapse :
      (G : GuardedStep) (J : CertifiedPhaseJG) →
      CL5CapabilityBridge G J →
      LiveCL5Debt G →
      AcceptS0 G →
      AcceptSPlus G J
    sterile-step-G : GuardedStep
    sterile-step-J : CertifiedPhaseJG
    sterile-no-cl5 : ¬ LiveCL5Debt sterile-step-G
    sterile-s0     : AcceptS0 sterile-step-G
    sterile-gamma0 : CertifiedPhaseJG.gamma sterile-step-J ≡ 0
    sterile-no-s+  : ¬ AcceptSPlus sterile-step-G sterile-step-J

law-v2-split-theorem : SplitTheoremStatement
law-v2-split-theorem = split-theorem
  cl5-s0-implies-splus
  ReachableTwoStepCountermodel.step2-guarded
  ReachableTwoStepCountermodel.step2-jg
  ReachableTwoStepCountermodel.step2-no-live-cl5-debt
  ReachableTwoStepCountermodel.step2-accept-S0
  ReachableTwoStepCountermodel.step2-gamma-zero
  ReachableTwoStepCountermodel.step2-blocked-Splus

------------------------------------------------------------------------
-- 8. Part C: All Four (nu, gamma) Quadrants & Zero Dependence on nu
------------------------------------------------------------------------
--
-- Verifies all four registered quadrants:
--   (0, 0)   : Redundant alias / definitional completion
--   (>0, 0)  : Step 2 owner-specific C_iface sterile discharge
--   (>0, >0) : Step 1 CL5 generic abstraction discharge
--   (0, >0)  : Integrative CL5 discharge (Transport / DischargeTransformer)
--              with nu = 0, fed directly into Part A `cl5-forces-positive-gamma`
--              to certify that Part A never uses nu > 0 as a crutch.

module FourQuadrantsVerification where

  ----------------------------------------------------------------------
  -- Quadrant (0, 0): Redundant alias / definitional completion
  ----------------------------------------------------------------------

  quad00-jg : CertifiedPhaseJG
  quad00-jg = record
    { RawGCapBefore   = ⊤
    ; RawGCapAfter    = ⊤
    ; _≈Before_       = λ _ _ → ⊤
    ; _≈After_        = λ _ _ → ⊤
    ; wk-raw          = λ x → x
    ; GCapBefore      = ⊤
    ; GCapAfter       = ⊤
    ; qBefore         = λ x → x
    ; qAfter          = λ x → x
    ; qBefore-surj    = λ tt → tt , refl
    ; qAfter-sound    = λ { {tt} {tt} _ → refl }
    ; qAfter-complete = λ _ → tt
    ; wk              = λ x → x
    ; wk-inj          = λ { {tt} {tt} _ → refl }
    ; wk-comm         = λ _ → refl
    ; nBefore         = 1
    ; nAfter          = 1
    ; gamma           = 0
    ; countBefore     = iso (λ tt → fzero) (λ { fzero → tt })
                            (λ { fzero → refl }) (λ { tt → refl })
    ; countAfter      = iso (λ tt → fzero) (λ { fzero → tt })
                            (λ { fzero → refl }) (λ { tt → refl })
    ; countMarg       = marginal-count
                          (λ { tt not-in → ⊥-elim (not-in tt refl) })
                          fin-zero-elim
                          (λ i _ → fin-zero-elim i)
                          (λ i _ → fin-zero-elim i)
                          (λ { tt not-in → ⊥-elim (not-in tt refl) })
    }

  quad00-sem : SemanticSidecar
  quad00-sem = semantic-sidecar ⊥ 0
    (iso ⊥-elim fin-zero-elim (λ ()) (λ ()))

  quad00-verified :
    (SemanticSidecar.nu quad00-sem ≡ 0) × (CertifiedPhaseJG.gamma quad00-jg ≡ 0)
  quad00-verified = refl , refl

  ----------------------------------------------------------------------
  -- Quadrant (>0, 0): Owner-specific C_iface discharge (Step 2)
  ----------------------------------------------------------------------

  quadPos0-verified :
    (1 ≤ SemanticSidecar.nu ReachableTwoStepCountermodel.step2-sem) ×
    (CertifiedPhaseJG.gamma ReachableTwoStepCountermodel.step2-jg ≡ 0)
  quadPos0-verified = s≤s z≤n , refl

  ----------------------------------------------------------------------
  -- Quadrant (>0, >0): CL5 generic universal interface (Step 1)
  ----------------------------------------------------------------------

  quadPosPos-verified :
    (1 ≤ SemanticSidecar.nu ReachableTwoStepCountermodel.step1-sem) ×
    (1 ≤ CertifiedPhaseJG.gamma ReachableTwoStepCountermodel.step1-jg)
  quadPosPos-verified =
    s≤s z≤n ,
    cl5-forces-positive-gamma
      ReachableTwoStepCountermodel.step1-guarded
      ReachableTwoStepCountermodel.step1-jg
      ReachableTwoStepCountermodel.step1-bridge
      ReachableTwoStepCountermodel.step1-s0
      ReachableTwoStepCountermodel.step1-cl5

  ----------------------------------------------------------------------
  -- Quadrant (0, >0): Integrative CL5 Discharge (nu = 0, gamma = 1)
  -- Stress-tests Part A directly with zero semantic novelty!
  ----------------------------------------------------------------------

  data IntClause : Set where
    cl-integrative-coherence : IntClause

  data IntObl : Set where
    obl-ctx-discharge-trans : IntObl

  data IntProof : IntObl → Set where
    pf-int : IntProof obl-ctx-discharge-trans

  quad0Pos-guarded : GuardedStep
  quad0Pos-guarded = record
    { Clause        = IntClause
    ; IsPaid        = λ _ → ⊤
    ; Obligation    = IntObl
    ; obl-kind      = λ _ → c-ctx
    ; DerivableInB  = λ _ → ⊥
    ; UnderivInB    = λ _ → ⊤
    ; disp-disjoint = λ _ d _ → d
    ; CL-admissible = ⊤
    ; DischargeProof = IntProof
    ; UsesClause    = λ _ _ → ⊤
    ; unpaid-discharge-in-B = λ p f → f cl-integrative-coherence tt tt
    }

  quad0Pos-s0 : AcceptS0 quad0Pos-guarded
  quad0Pos-s0 = accept-S0 obl-ctx-discharge-trans tt tt (λ { obl-ctx-discharge-trans _ → pf-int })
                  (λ _ _ → obl-ctx-discharge-trans , tt , tt)

  quad0Pos-cl5 : LiveCL5Debt quad0Pos-guarded
  quad0Pos-cl5 = live-cl5 obl-ctx-discharge-trans refl tt

  data IntCapBefore : Set where
    cap-old-abs : IntCapBefore

  data IntCapAfter : Set where
    cap-wk-abs          : IntCapAfter
    cap-new-dch-trans   : IntCapAfter

  int-eq-after : IntCapAfter → IntCapAfter → Set
  int-eq-after cap-wk-abs        cap-wk-abs        = ⊤
  int-eq-after cap-new-dch-trans cap-new-dch-trans = ⊤
  int-eq-after cap-wk-abs        cap-new-dch-trans = ⊥
  int-eq-after cap-new-dch-trans cap-wk-abs        = ⊥

  int-wk : IntCapBefore → IntCapAfter
  int-wk cap-old-abs = cap-wk-abs

  quad0Pos-jg : CertifiedPhaseJG
  quad0Pos-jg = record
    { RawGCapBefore   = IntCapBefore
    ; RawGCapAfter    = IntCapAfter
    ; _≈Before_       = λ _ _ → ⊤
    ; _≈After_        = int-eq-after
    ; wk-raw          = int-wk
    ; GCapBefore      = IntCapBefore
    ; GCapAfter       = IntCapAfter
    ; qBefore         = λ x → x
    ; qAfter          = λ x → x
    ; qBefore-surj    = λ x → x , refl
    ; qAfter-sound    = λ { {cap-wk-abs}        {cap-wk-abs}        _ → refl
                          ; {cap-new-dch-trans} {cap-new-dch-trans} _ → refl }
    ; qAfter-complete = λ { {cap-wk-abs}        refl → tt
                          ; {cap-new-dch-trans} refl → tt }
    ; wk              = int-wk
    ; wk-inj          = λ { {cap-old-abs} {cap-old-abs} _ → refl }
    ; wk-comm         = λ _ → refl
    ; nBefore         = 1
    ; nAfter          = 2
    ; gamma           = 1
    ; countBefore     = iso (λ { cap-old-abs → fzero })
                            (λ { fzero → cap-old-abs })
                            (λ { fzero → refl })
                            (λ { cap-old-abs → refl })
    ; countAfter      = iso (λ { cap-wk-abs → fzero ; cap-new-dch-trans → fsuc fzero })
                            (λ { fzero → cap-wk-abs ; (fsuc fzero) → cap-new-dch-trans })
                            (λ { fzero → refl ; (fsuc fzero) → refl })
                            (λ { cap-wk-abs → refl ; cap-new-dch-trans → refl })
    ; countMarg       = marginal-count
                          (λ { cap-wk-abs not-in → ⊥-elim (not-in cap-old-abs refl)
                             ; cap-new-dch-trans _ → fzero })
                          (λ { fzero → cap-new-dch-trans })
                          (λ { fzero cap-old-abs () })
                          (λ { fzero _ → refl })
                          (λ { cap-wk-abs not-in → ⊥-elim (not-in cap-old-abs refl)
                             ; cap-new-dch-trans _ → refl })
    }

  quad0Pos-bridge : CL5CapabilityBridge quad0Pos-guarded quad0Pos-jg
  quad0Pos-bridge = cl5-bridge
    (λ _ _ _ _ → role-discharge-transformer)
    (λ _ _ _ _ → cap-new-dch-trans)
    (λ { _ _ _ _ cap-old-abs () })

  -- Semantic novelty is strictly ZERO (empty SemMarg2)!
  quad0Pos-sem : SemanticSidecar
  quad0Pos-sem = semantic-sidecar ⊥ 0
    (iso ⊥-elim fin-zero-elim (λ ()) (λ ()))

  -- Directly invoke Part A on this nu = 0 integrative model!
  quad0Pos-gamma-by-part-A : 1 ≤ CertifiedPhaseJG.gamma quad0Pos-jg
  quad0Pos-gamma-by-part-A =
    cl5-forces-positive-gamma
      quad0Pos-guarded quad0Pos-jg quad0Pos-bridge quad0Pos-s0 quad0Pos-cl5

  quad0Pos-enlargement-by-part-A : 1 < 2
  quad0Pos-enlargement-by-part-A =
    cl5-forces-strict-gcap-enlargement
      quad0Pos-guarded quad0Pos-jg quad0Pos-bridge quad0Pos-s0 quad0Pos-cl5

  quad0Pos-verified :
    (SemanticSidecar.nu quad0Pos-sem ≡ 0) ×
    (1 ≤ CertifiedPhaseJG.gamma quad0Pos-jg)
  quad0Pos-verified = refl , quad0Pos-gamma-by-part-A
