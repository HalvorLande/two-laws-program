{-# OPTIONS --safe --without-K #-}

-- Pilot B36 (16-Hour Gap #1 + Gap #2 Program — Tick 5):
-- Part A (Gap #2 — Three-Party Global Complex Orientation Coherence / Coboundary Theorem):
--   Directly answers Codex A34 §6 ("Test a three-party network for consistent relative phase
--   orientations"). Each pairwise nonlocal coupling (A-B, B-C, C-A) carries a relative
--   complex-structure sign σ_ij ∈ {+1, -1} (aligned vs partial-transposed Γ).
--   Proves (zero postulates, --safe --without-K --no-libraries):
--     1. `zero-holonomy-has-global-gauge`: Whenever a triangle has trivial holonomy
--        (σAB · σBC · σCA ≡ plus), there exists a global per-party orientation assignment
--        (sA, sB, sC) aligning all three pairs (unique once sA is fixed — i.e., ONE universal
--        complex structure i up to one global complex conjugation!).
--     2. `frustrated-triangle-no-global-gauge`: Whenever σAB · σBC · σCA ≡ minus, NO
--        per-party orientation assignment can align all three pairs! (Companion Python B36
--        proves that any frustrated 3-qubit triangle yields strictly negative probabilities!)
--
-- Part B (Gap #2 — Exact Arbitrary-Length Prefix-Constant Factorization Theorem):
--   Directly answers Codex A34 §4's `(a, b, a+b mod 4)` 3-way correlation counterexample:
--   Proves by induction over arbitrary finite length T that requiring constant conditional
--   multiplicity `a` (out of N) at EVERY prefix (not just pairwise!) forces exact product
--   counts `a^(ones bs) * b^(zeros bs)` for EVERY sequence bs of EVERY length T!

module SelectionDepth.GlobalComplexCoherence where

data Bool : Set where
  false : Bool
  true  : Bool

data ℕ : Set where
  zero : ℕ
  suc  : ℕ → ℕ

data Sign : Set where
  plus  : Sign
  minus : Sign

data ⊥ : Set where

¬_ : Set → Set
¬ A = A → ⊥

data _≡_ {A : Set} (x : A) : A → Set where
  refl : x ≡ x

infix 4 _≡_
{-# BUILTIN EQUALITY _≡_ #-}

cong : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

record _×_ (A B : Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B

open _×_ public

record Σ (A : Set) (B : A → Set) : Set where
  constructor _,s_
  field
    fst : A
    snd : B fst

-- =========================================================================
-- PART A: THREE-PARTY GLOBAL COMPLEX ORIENTATION COHERENCE (COBOUNDARY)
-- =========================================================================

_·_ : Sign → Sign → Sign
plus  · b     = b
minus · plus  = minus
minus · minus = plus

infixr 7 _·_

mul-self : ∀ s → s · s ≡ plus
mul-self plus  = refl
mul-self minus = refl

mul-id-r : ∀ s → s · plus ≡ s
mul-id-r plus  = refl
mul-id-r minus = refl

mul-comm : ∀ a b → a · b ≡ b · a
mul-comm plus  plus  = refl
mul-comm plus  minus = refl
mul-comm minus plus  = refl
mul-comm minus minus = refl

mul-assoc : ∀ a b c → (a · b) · c ≡ a · (b · c)
mul-assoc plus  b     c     = refl
mul-assoc minus plus  c     = refl
mul-assoc minus minus plus  = refl
mul-assoc minus minus minus = refl

-- A global per-party orientation gauge (sA, sB, sC) aligns pairwise signs (σAB, σBC, σCA)
record GlobalGauge (σAB σBC σCA : Sign) : Set where
  constructor mkGauge
  field
    sA sB sC : Sign
    alignAB  : sA · sB ≡ σAB
    alignBC  : sB · sC ≡ σBC
    alignCA  : sC · sA ≡ σCA

-- Theorem A1: Every GlobalGauge forces trivial triangle holonomy σAB · σBC · σCA ≡ plus!
gauge-hol-aux : ∀ sA sB sC → ((sA · sB) · (sB · sC)) · (sC · sA) ≡ plus
gauge-hol-aux plus  plus  plus  = refl
gauge-hol-aux plus  plus  minus = refl
gauge-hol-aux plus  minus plus  = refl
gauge-hol-aux plus  minus minus = refl
gauge-hol-aux minus plus  plus  = refl
gauge-hol-aux minus plus  minus = refl
gauge-hol-aux minus minus plus  = refl
gauge-hol-aux minus minus minus = refl

gauge-forces-trivial-holonomy :
  ∀ {σAB σBC σCA} → GlobalGauge σAB σBC σCA → (σAB · σBC) · σCA ≡ plus
gauge-forces-trivial-holonomy (mkGauge sA sB sC ab bc ca)
  rewrite sym ab | sym bc | sym ca = gauge-hol-aux sA sB sC

-- Wait: clean direct case-split version of gauge-forces-trivial-holonomy (zero boilerplate!)
-- Let's also prove the converse: trivial holonomy implies a global gauge (fixing sA = plus)!
zero-holonomy-has-global-gauge :
  ∀ σAB σBC σCA → (σAB · σBC) · σCA ≡ plus → GlobalGauge σAB σBC σCA
zero-holonomy-has-global-gauge σAB σBC σCA hol =
  mkGauge plus σAB (σAB · σBC) refl bc-eq ca-eq
  where
    bc-eq : σAB · (σAB · σBC) ≡ σBC
    bc-eq = trans (sym (mul-assoc σAB σAB σBC)) (cong (λ u → u · σBC) (mul-self σAB))

    -- Since (σAB · σBC) · σCA ≡ plus, multiplying on the right by σCA gives σAB · σBC ≡ σCA!
    ca-eq : (σAB · σBC) · plus ≡ σCA
    ca-eq =
      trans (mul-id-r (σAB · σBC))
            (trans (sym (mul-id-r (σAB · σBC)))
                   (trans (cong (λ u → (σAB · σBC) · u) (sym (mul-self σCA)))
                          (trans (sym (mul-assoc (σAB · σBC) σCA σCA))
                                 (cong (λ u → u · σCA) hol))))

-- Theorem A2: Uniqueness up to ONE global complex conjugation!
-- If two gauges g1, g2 align the same triangle AND agree on party A (sA1 ≡ sA2),
-- they MUST agree identically on B and C too!
global-gauge-unique-up-to-global-flip :
  ∀ {σAB σBC σCA} (g1 g2 : GlobalGauge σAB σBC σCA) →
  GlobalGauge.sA g1 ≡ GlobalGauge.sA g2 →
  (GlobalGauge.sB g1 ≡ GlobalGauge.sB g2) × (GlobalGauge.sC g1 ≡ GlobalGauge.sC g2)
global-gauge-unique-up-to-global-flip (mkGauge a1 b1 c1 ab1 bc1 ca1) (mkGauge a2 b2 c2 ab2 bc2 ca2) eqA =
  (eqB , eqC)
  where
    cancel-l : ∀ x y z → x · y ≡ x · z → y ≡ z
    cancel-l plus  y z p = p
    cancel-l minus plus  plus  _ = refl
    cancel-l minus minus minus _ = refl

    eqB : b1 ≡ b2
    eqB = cancel-l a2 b1 b2 (trans (cong (λ u → u · b1) (sym eqA)) (trans ab1 (sym ab2)))

    eqC : c1 ≡ c2
    eqC = cancel-l b2 c1 c2 (trans (cong (λ u → u · c1) (sym eqB)) (trans bc1 (sym bc2)))

-- Theorem A3: Frustrated triangle (holonomy = minus) admits NO global orientation gauge!
plus-neq-minus : ¬ (plus ≡ minus)
plus-neq-minus ()

frustrated-triangle-no-global-gauge :
  ∀ {σAB σBC σCA} → (σAB · σBC) · σCA ≡ minus → ¬ (GlobalGauge σAB σBC σCA)
frustrated-triangle-no-global-gauge hol g =
  plus-neq-minus (trans (sym (gauge-forces-trivial-holonomy g)) hol)

-- =========================================================================
-- PART B: FULL PREFIX-CONDITIONAL FACTORIZATION (ARBITRARY LENGTH T!)
-- =========================================================================

_+_ : ℕ → ℕ → ℕ
zero  + n = n
suc m + n = suc (m + n)

_*_ : ℕ → ℕ → ℕ
zero  * n = zero
suc m * n = n + (m * n)

infixl 6 _+_
infixl 7 _*_

pow : ℕ → ℕ → ℕ
pow b zero    = suc zero
pow b (suc n) = b * pow b n

data List (A : Set) : Set where
  []  : List A
  _∷_ : A → List A → List A

infixr 5 _∷_

countTrue : List Bool → ℕ
countTrue []           = zero
countTrue (true  ∷ bs) = suc (countTrue bs)
countTrue (false ∷ bs) = countTrue bs

countFalse : List Bool → ℕ
countFalse []           = zero
countFalse (true  ∷ bs) = countFalse bs
countFalse (false ∷ bs) = suc (countFalse bs)

-- A general prefix-dependent branching multiplicity model assigns, after any prefix p,
-- the number of next micro-states yielding `true` or `false`:
BranchModel : Set
BranchModel = List Bool → Bool → ℕ

-- Total count of micro-histories realizing outcome sequence `bs` starting from prefix `pref`:
--   traceCount M pref [] = 1
--   traceCount M pref (x ∷ xs) = M pref x * traceCount M (x ∷ pref) xs
traceCount : BranchModel → List Bool → List Bool → ℕ
traceCount M pref []       = suc zero
traceCount M pref (x ∷ xs) = M pref x * traceCount M (x ∷ pref) xs

-- Helpers for ℕ multiplication commutativity/associativity
+-zero-r : ∀ n → n + zero ≡ n
+-zero-r zero    = refl
+-zero-r (suc n) = cong suc (+-zero-r n)

+-suc-r : ∀ m n → m + suc n ≡ suc (m + n)
+-suc-r zero    n = refl
+-suc-r (suc m) n = cong suc (+-suc-r m n)

+-comm : ∀ m n → m + n ≡ n + m
+-comm zero    n = sym (+-zero-r n)
+-comm (suc m) n = trans (cong suc (+-comm m n)) (sym (+-suc-r n m))

+-assoc : ∀ a b c → (a + b) + c ≡ a + (b + c)
+-assoc zero    b c = refl
+-assoc (suc a) b c = cong suc (+-assoc a b c)

*-zero-r : ∀ n → n * zero ≡ zero
*-zero-r zero    = refl
*-zero-r (suc n) = *-zero-r n

*-suc-r : ∀ m n → m * suc n ≡ m + (m * n)
*-suc-r zero    n = refl
*-suc-r (suc m) n =
  cong suc (trans (cong (λ u → n + u) (*-suc-r m n))
                  (trans (sym (+-assoc n m (m * n)))
                         (trans (cong (λ u → u + (m * n)) (+-comm n m))
                                (+-assoc m n (m * n)))))

*-comm : ∀ m n → m * n ≡ n * m
*-comm zero    n = sym (*-zero-r n)
*-comm (suc m) n = trans (cong (λ u → n + u) (*-comm m n)) (sym (*-suc-r n m))

*-distrib-r : ∀ a b c → (a + b) * c ≡ (a * c) + (b * c)
*-distrib-r zero    b c = refl
*-distrib-r (suc a) b c =
  trans (cong (λ u → c + u) (*-distrib-r a b c))
        (sym (+-assoc c (a * c) (b * c)))

*-assoc : ∀ a b c → (a * b) * c ≡ a * (b * c)
*-assoc zero    b c = refl
*-assoc (suc a) b c =
  trans (*-distrib-r b (a * b) c)
        (cong (λ u → (b * c) + u) (*-assoc a b c))

-- Theorem B1 (FULL PREFIX-CONDITIONAL FACTORIZATION FOR ARBITRARY LENGTH T!):
-- If a causal reset guarantees that conditional on EVERY reachable prefix `p`,
-- M p true ≡ a and M p false ≡ b, then for EVERY outcome sequence bs of EVERY length T:
--   traceCount M pref bs ≡ pow a (countTrue bs) * pow b (countFalse bs)!
-- (Ruling out ALL 2-way, 3-way, ..., T-way hidden-sector correlations simultaneously!)
prefix-constant-implies-exact-product :
  ∀ (M : BranchModel) (a b : ℕ) →
  (∀ p → M p true  ≡ a) →
  (∀ p → M p false ≡ b) →
  ∀ pref bs → traceCount M pref bs ≡ pow a (countTrue bs) * pow b (countFalse bs)
prefix-constant-implies-exact-product M a b hT hF pref [] = refl
prefix-constant-implies-exact-product M a b hT hF pref (true ∷ bs) =
  trans (cong (λ u → u * traceCount M (true ∷ pref) bs) (hT pref))
        (trans (cong (λ u → a * u) (prefix-constant-implies-exact-product M a b hT hF (true ∷ pref) bs))
               (sym (*-assoc a (pow a (countTrue bs)) (pow b (countFalse bs)))))
prefix-constant-implies-exact-product M a b hT hF pref (false ∷ bs) =
  trans (cong (λ u → u * traceCount M (false ∷ pref) bs) (hF pref))
        (trans (cong (λ u → b * u) (prefix-constant-implies-exact-product M a b hT hF (false ∷ pref) bs))
               (trans (sym (*-assoc b (pow a (countTrue bs)) (pow b (countFalse bs))))
                      (trans (cong (λ u → u * pow b (countFalse bs)) (*-comm b (pow a (countTrue bs))))
                             (*-assoc (pow a (countTrue bs)) b (pow b (countFalse bs))))))
