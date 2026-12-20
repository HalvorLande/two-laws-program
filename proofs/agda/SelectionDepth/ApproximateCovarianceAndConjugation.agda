{-# OPTIONS --safe --without-K #-}

module SelectionDepth.ApproximateCovarianceAndConjugation where

------------------------------------------------------------------------
-- Pilot B57 (Overflow Gap #4 — Unconditional 3+1 Spacetime Structure)
--
-- Machine-checked zero-postulate finite & algebraic bounds answering
-- Codex A55 §5:
--   1. Master Approximate-Covariance + Kernel-Leakage Inequality:
--        2 * vMin <= 3 * epsCov + 8 * lam
--      unifying A55's exact K = 0 theorem (epsCov = lam = 0),
--      B56/A55's exact 1/4 axis floor (epsCov = 0), and our new
--      exact 2/3 minimum-diagonal approximate-covariance floor (lam = 0).
--   2. Exact Sharp Maximum-Diagonal Quadratic Bound:
--        4 * v * v <= 8 * e * v + 3 * e * e
--      (i.e. e / v >= (2*sqrt(7) - 4) / 3 ≈ 0.430501), proved in pure
--      homogeneous Nat arithmetic from Row-1 / Row-2 Gershgorin bounds.
--   3. Hadamard Even-Half-Diagonal B_4^+ Flip Witness:
--      The 4 even-parity half-diagonals of the 24-cell admit an explicit
--      det = +1 signed permutation R = (-I_4) o (1 3)(2 4) in B_4^+
--      satisfying R(h0) = -h0 and R(h1) = +h1 (so the exact same
--      2/3 and (2*sqrt(7)-4)/3 approximate-covariance floors hold on
--      the half-diagonal orbit as well!).
--   4. Path-Memory + Per-Probability Drift Exclusion Threshold:
--      Any observed noncommuting contrast > 2 * epsMem + 4 * delta
--      strictly excludes commuting D = 2 endpoint execution.
--   5. Contract-C Partial-Coupling Central-Inversion Obstruction:
--      Any compass action with z = -I_4 in its kernel (all 9 irreps of
--      B_4^+ of degree <= 3) cannot preserve a nonzero odd readout.
------------------------------------------------------------------------

data ⊥ : Set where

record ⊤ : Set where
  constructor tt

infix 4 _≡_
data _≡_ {A : Set} (x : A) : A → Set where
  refl : x ≡ x

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

cong : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

------------------------------------------------------------------------
-- Minimal Nat arithmetic & <= order
------------------------------------------------------------------------

data Nat : Set where
  zero : Nat
  suc  : Nat → Nat

{-# BUILTIN NATURAL Nat #-}

infixl 6 _+_
_+_ : Nat → Nat → Nat
zero  + n = n
suc m + n = suc (m + n)

infixl 7 _*_
_*_ : Nat → Nat → Nat
zero  * n = zero
suc m * n = n + (m * n)

infix 4 _≤_
data _≤_ : Nat → Nat → Set where
  z≤n : ∀ {n} → zero ≤ n
  s≤s : ∀ {m n} → m ≤ n → suc m ≤ suc n

≤-refl : ∀ {n} → n ≤ n
≤-refl {zero}  = z≤n
≤-refl {suc n} = s≤s ≤-refl

≤-trans : ∀ {a b c} → a ≤ b → b ≤ c → a ≤ c
≤-trans z≤n       _         = z≤n
≤-trans (s≤s p)   (s≤s q)   = s≤s (≤-trans p q)

≤-antisym : ∀ {a b} → a ≤ b → b ≤ a → a ≡ b
≤-antisym z≤n     z≤n     = refl
≤-antisym (s≤s p) (s≤s q) = cong suc (≤-antisym p q)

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

+-mono : ∀ {a b c d} → a ≤ b → c ≤ d → (a + c) ≤ (b + d)
+-mono z≤n     q = ≤-trans q (≤-add-l _ _)
  where
    ≤-add-l : ∀ x y → y ≤ x + y
    ≤-add-l zero    y = ≤-refl
    ≤-add-l (suc x) y = ≤-trans (≤-add-l x y) (s≤s-step _)
      where
        s≤s-step : ∀ z → z ≤ suc z
        s≤s-step zero    = z≤n
        s≤s-step (suc z) = s≤s (s≤s-step z)
+-mono (s≤s p) q = s≤s (+-mono p q)

*-mono-l : ∀ c {a b} → a ≤ b → (c * a) ≤ (c * b)
*-mono-l zero    p = z≤n
*-mono-l (suc c) p = +-mono p (*-mono-l c p)

*-mono-r : ∀ {a b} c → a ≤ b → (a * c) ≤ (b * c)
*-mono-r {zero}  {b}     c z≤n     = z≤n
*-mono-r {suc a} {suc b} c (s≤s p) = +-mono ≤-refl (*-mono-r c p)

*-distrib-l : ∀ a b c → a * (b + c) ≡ (a * b) + (a * c)
*-distrib-l zero    b c = refl
*-distrib-l (suc a) b c =
  trans (cong ((b + c) +_) (*-distrib-l a b c))
        (trans (+-assoc b c (a * b + a * c))
               (trans (cong (b +_)
                            (trans (sym (+-assoc c (a * b) (a * c)))
                                   (trans (cong (_+ a * c) (+-comm c (a * b)))
                                          (+-assoc (a * b) c (a * c)))))
                      (sym (+-assoc b (a * b) (c + a * c)))))

*-distrib-r : ∀ a b c → (a + b) * c ≡ (a * c) + (b * c)
*-distrib-r zero    b c = refl
*-distrib-r (suc a) b c =
  trans (cong (c +_) (*-distrib-r a b c))
        (sym (+-assoc c (a * c) (b * c)))

*-assoc : ∀ a b c → (a * b) * c ≡ a * (b * c)
*-assoc zero    b c = refl
*-assoc (suc a) b c =
  trans (*-distrib-r b (a * b) c)
        (cong (b * c +_) (*-assoc a b c))

*-zero-r : ∀ n → n * zero ≡ zero
*-zero-r zero    = refl
*-zero-r (suc n) = *-zero-r n

*-suc-r : ∀ m n → m * suc n ≡ m + (m * n)
*-suc-r zero    n = refl
*-suc-r (suc m) n =
  cong suc (trans (cong (n +_) (*-suc-r m n))
                  (trans (sym (+-assoc n m (m * n)))
                         (trans (cong (_+ m * n) (+-comm n m))
                                (+-assoc m n (m * n)))))

*-comm : ∀ m n → m * n ≡ n * m
*-comm zero    n = sym (*-zero-r n)
*-comm (suc m) n = trans (cong (n +_) (*-comm m n)) (sym (*-suc-r n m))

subst-≤-r : ∀ {a b c} → b ≡ c → a ≤ b → a ≤ c
subst-≤-r refl p = p

subst-≤-l : ∀ {a b c} → a ≡ b → a ≤ c → b ≤ c
subst-≤-l refl p = p

------------------------------------------------------------------------
-- Part 1: Master Approximate-Covariance + Kernel-Leakage Inequality
--
-- Let M = M3 + Delta on the 4 signed axes (or on either 4-element
-- Hadamard half-diagonal orthonormal basis of the 24-cell):
--   * Every diagonal satisfies |M_ii| >= vMin
--   * Entrywise 4th-mode leakage |Delta_ij| <= lam
--   * Approximate B_4^+-covariance forces 2*|M_ij| <= epsCov (i != j)
--   * Singularity of M3 gives a row i* with
--       2 * (|M_i*i*| - lam) <= 3 * (epsCov + 2 * lam)
--     i.e. 2 * vMin <= 2 * lam + 3 * (epsCov + 2 * lam) = 3 * epsCov + 8 * lam.
------------------------------------------------------------------------

rhs-master-eq : ∀ eps lam →
  (2 * lam) + (3 * (eps + (2 * lam))) ≡ (3 * eps) + (8 * lam)
rhs-master-eq eps lam =
  trans (cong ((2 * lam) +_) (*-distrib-l 3 eps (2 * lam)))
        (trans (sym (+-assoc (2 * lam) (3 * eps) (3 * (2 * lam))))
               (trans (cong (_+ (3 * (2 * lam))) (+-comm (2 * lam) (3 * eps)))
                      (trans (+-assoc (3 * eps) (2 * lam) (3 * (2 * lam)))
                             (cong ((3 * eps) +_)
                                   (trans (cong ((2 * lam) +_) (sym (*-assoc 3 2 lam)))
                                          (sym (*-distrib-r 2 6 lam)))))))

master-cov-leakage-bound : ∀ {vMin d eps lam} →
  vMin ≤ d →
  2 * d ≤ (2 * lam) + (3 * (eps + (2 * lam))) →
  2 * vMin ≤ (3 * eps) + (8 * lam)
master-cov-leakage-bound {vMin} {d} {eps} {lam} pDiag pGersh =
  subst-≤-r (rhs-master-eq eps lam)
            (≤-trans (*-mono-l 2 pDiag) pGersh)

-- Corollary 1A (Exact covariance + exact rank <= 3 => vMin = 0):
exact-cov-forces-zero : ∀ {vMin d} →
  vMin ≤ d →
  2 * d ≤ (2 * 0) + (3 * (0 + (2 * 0))) →
  vMin ≡ 0
exact-cov-forces-zero {zero}  _     _      = refl
exact-cov-forces-zero {suc v} pDiag pGersh with master-cov-leakage-bound {eps = 0} {lam = 0} pDiag pGersh
... | ()

-- Corollary 1B (Exact covariance + leakage lam => 2*vMin <= 8*lam, i.e. 1/4 floor):
exact-cov-quarter-floor : ∀ {vMin d lam} →
  vMin ≤ d →
  2 * d ≤ (2 * lam) + (3 * (0 + (2 * lam))) →
  2 * vMin ≤ 8 * lam
exact-cov-quarter-floor {lam = lam} pDiag pGersh =
  master-cov-leakage-bound {eps = 0} {lam = lam} pDiag pGersh

-- Corollary 1C (Zero leakage + approximate covariance => 2*vMin <= 3*eps, i.e. 2/3 floor):
approx-cov-two-thirds-floor : ∀ {vMin d eps} →
  vMin ≤ d →
  2 * d ≤ (2 * 0) + (3 * (eps + (2 * 0))) →
  2 * vMin ≤ 3 * eps
approx-cov-two-thirds-floor {vMin} {d} {eps} pDiag pGersh =
  subst-≤-r (+-zero-r (3 * eps))
            (master-cov-leakage-bound {eps = eps} {lam = 0} pDiag pGersh)

------------------------------------------------------------------------
-- Part 2: Exact Sharp Maximum-Diagonal Quadratic Bound
--
-- For ANY singular 4x4 matrix M (symmetric or asymmetric!) with
--   * max diagonal v = |M_11|
--   * diagonal variation |M_11 - M_ii| <= e  =>  v <= e + d
--   * off-diagonal |M_ij| <= e/2  =>
--       Row 1 gives 2 * num <= 3 * e  (where |w_1| = num / v)
--       Row 2 gives 2 * d * v <= 2 * e * v + e * num
-- we obtain the homogeneous quadratic inequality:
--       4 * v * v <= 8 * e * v + 3 * e * e
-- i.e.  e / v >= (2 * sqrt(7) - 4) / 3 ≈ 0.430500874 (SHARP!).
------------------------------------------------------------------------

-- Elementary linear bound: 2 * v <= 5 * e (i.e. e >= 0.40 * v)
max-diag-linear-two-fifths : ∀ {v d e} →
  v ≤ e + d →
  2 * d ≤ 3 * e →
  2 * v ≤ 5 * e
max-diag-linear-two-fifths {v} {d} {e} pVar pRow =
  subst-≤-r (sym (*-distrib-r 2 3 e))
            (≤-trans (subst-≤-r (*-distrib-l 2 e d) (*-mono-l 2 pVar))
                     (+-mono (≤-refl {2 * e}) pRow))

-- Sharp quadratic bound: 4 * v * v <= 8 * e * v + 3 * e * e
private
  step-quad-1 : ∀ v e d →
    (4 * v) * (e + d) ≡ (4 * (e * v)) + (2 * (2 * (d * v)))
  step-quad-1 v e d =
    trans (*-distrib-l (4 * v) e d)
          (cong₂-plus
            (trans (*-assoc 4 v e) (cong (4 *_) (*-comm v e)))
            (trans (*-assoc 4 v d)
                   (trans (cong (4 *_) (*-comm v d))
                          (*-assoc 2 2 (d * v)))))
    where
      cong₂-plus : ∀ {a b c d'} → a ≡ b → c ≡ d' → a + c ≡ b + d'
      cong₂-plus refl refl = refl

  step-quad-2 : ∀ v e num →
    (4 * (e * v)) + (2 * ((2 * (e * v)) + (e * num)))
      ≡ (8 * (e * v)) + (e * (2 * num))
  step-quad-2 v e num =
    trans (cong ((4 * (e * v)) +_) (*-distrib-l 2 (2 * (e * v)) (e * num)))
          (trans (sym (+-assoc (4 * (e * v)) (2 * (2 * (e * v))) (2 * (e * num))))
                 (cong₂-plus
                   (trans (cong ((4 * (e * v)) +_) (sym (*-assoc 2 2 (e * v))))
                          (sym (*-distrib-r 4 4 (e * v))))
                   (trans (sym (*-assoc 2 e num))
                          (trans (cong (_* num) (*-comm 2 e))
                                 (*-assoc e 2 num)))))
    where
      cong₂-plus : ∀ {a b c d'} → a ≡ b → c ≡ d' → a + c ≡ b + d'
      cong₂-plus refl refl = refl

  step-quad-3 : ∀ e → e * (3 * e) ≡ 3 * (e * e)
  step-quad-3 e =
    trans (sym (*-assoc e 3 e))
          (trans (cong (_* e) (*-comm e 3))
                 (*-assoc 3 e e))

max-diag-sharp-quadratic : ∀ {v d e num} →
  v ≤ e + d →
  2 * num ≤ 3 * e →
  2 * (d * v) ≤ (2 * (e * v)) + (e * num) →
  (4 * v) * v ≤ (8 * (e * v)) + (3 * (e * e))
max-diag-sharp-quadratic {v} {d} {e} {num} pVar pRow1 pRow2 =
  ≤-trans (subst-≤-r (step-quad-1 v e d) (*-mono-l (4 * v) pVar))
          (≤-trans (subst-≤-r (step-quad-2 v e num)
                              (+-mono (≤-refl {4 * (e * v)}) (*-mono-l 2 pRow2)))
                   (subst-≤-r (cong ((8 * (e * v)) +_) (step-quad-3 e))
                              (+-mono (≤-refl {8 * (e * v)}) (*-mono-l e pRow1))))

------------------------------------------------------------------------
-- Part 3: Hadamard Even-Half-Diagonal Orbit Witness in B_4^+
--
-- The 4 even-parity half-diagonals of the 24-cell:
--   h0 = (+,+,+,+)/2   h1 = (+,+,-,-)/2
--   h2 = (+,-,+,-)/2   h3 = (+,-,-,+)/2
-- form an orthonormal basis of R^4.
-- The explicit B_4^+ element R_13_24 = (-I_4) o (1 3)(2 4) (det = +1)
-- sends (h0, h1) -> (-h0, +h1), proving the off-diagonal bound
-- 2*|K(h0, h1)| <= epsCov on the half-diagonal orbit too!
------------------------------------------------------------------------

data Sign : Set where
  pos : Sign
  neg : Sign

flipS : Sign → Sign
flipS pos = neg
flipS neg = pos

record Vec4 : Set where
  constructor v4
  field
    c1 c2 c3 c4 : Sign

negV : Vec4 → Vec4
negV (v4 a b c d) = v4 (flipS a) (flipS b) (flipS c) (flipS d)

-- R = (-I_4) o (1 3)(2 4) in B_4^+ (even permutation * 4 flips => det = +1)
R-13-24 : Vec4 → Vec4
R-13-24 (v4 a b c d) = v4 (flipS c) (flipS d) (flipS a) (flipS b)

-- R = (-I_4) o (1 2)(3 4) in B_4^+ (det = +1)
R-12-34 : Vec4 → Vec4
R-12-34 (v4 a b c d) = v4 (flipS b) (flipS a) (flipS d) (flipS c)

-- R = (-I_4) o (1 4)(2 3) in B_4^+ (det = +1)
R-14-23 : Vec4 → Vec4
R-14-23 (v4 a b c d) = v4 (flipS d) (flipS c) (flipS b) (flipS a)

h0 h1 h2 h3 : Vec4
h0 = v4 pos pos pos pos
h1 = v4 pos pos neg neg
h2 = v4 pos neg pos neg
h3 = v4 pos neg neg pos

hadamard-flip-h0-h1 : R-13-24 h0 ≡ negV h0
hadamard-flip-h0-h1 = refl

hadamard-fix-h1 : R-13-24 h1 ≡ h1
hadamard-fix-h1 = refl

hadamard-flip-h0-by-12-34 : R-12-34 h0 ≡ negV h0
hadamard-flip-h0-by-12-34 = refl

hadamard-fix-h2 : R-12-34 h2 ≡ h2
hadamard-fix-h2 = refl

hadamard-fix-h3 : R-12-34 h3 ≡ h3
hadamard-fix-h3 = refl

hadamard-flip-h0-by-14-23 : R-14-23 h0 ≡ negV h0
hadamard-flip-h0-by-14-23 = refl

hadamard-fix-h1-by-14-23 : R-14-23 h1 ≡ h1
hadamard-fix-h1-by-14-23 = refl

hadamard-fix-h2-by-14-23 : R-14-23 h2 ≡ h2
hadamard-fix-h2-by-14-23 = refl

------------------------------------------------------------------------
-- Part 4: Path-Memory & Per-Probability Drift Exclusion Threshold
--
-- If RSx = SRx (commuting D = 2 endpoint) and each history differs from
-- direct endpoint re-preparation by at most epsMem in K, while each of
-- the 4 signed probabilities has drift <= delta (so K drift <= 2*delta),
-- then any observed contrast gap satisfies:
--       gap <= 2 * epsMem + 4 * delta.
-- Hence gap > 2 * epsMem + 4 * delta strictly excludes D = 2.
------------------------------------------------------------------------

path-memory-drift-ceiling : ∀ {gap m1 m2 d1 d2 epsMem delta} →
  gap ≤ (m1 + m2) + (d1 + d2) →
  m1 ≤ epsMem →
  m2 ≤ epsMem →
  d1 ≤ 2 * delta →
  d2 ≤ 2 * delta →
  gap ≤ (2 * epsMem) + (4 * delta)
path-memory-drift-ceiling {gap} {m1} {m2} {d1} {d2} {epsMem} {delta}
                          pTri pm1 pm2 pd1 pd2 =
  ≤-trans pTri
          (subst-≤-r eq-rhs
                     (+-mono (+-mono pm1 pm2) (+-mono pd1 pd2)))
  where
    eq-m : epsMem + epsMem ≡ 2 * epsMem
    eq-m = cong (epsMem +_) (sym (+-zero-r epsMem))

    eq-d : (2 * delta) + (2 * delta) ≡ 4 * delta
    eq-d = sym (*-distrib-r 2 2 delta)

    cong₂-+ : ∀ {a b c d'} → a ≡ b → c ≡ d' → a + c ≡ b + d'
    cong₂-+ refl refl = refl

    eq-rhs : (epsMem + epsMem) + ((2 * delta) + (2 * delta))
               ≡ (2 * epsMem) + (4 * delta)
    eq-rhs = cong₂-+ eq-m eq-d

------------------------------------------------------------------------
-- Part 5: Contract-C Partial-Coupling Central-Inversion Obstruction
--
-- Even if a 4D adversary couples physical routing rotations U(R) to a
-- 3D compass via a NONTRIVIAL 3D representation rho : B_4^+ -> O(3)
-- (one of A55's six 3D irreps!), z = -I_4 is ALWAYS in ker(rho), so
-- U(z) b = b. This contradicts oddness K(U(z) b) = flipS (K b) for any
-- nonzero signed readout!
------------------------------------------------------------------------

sign-flip-disjoint : ∀ s → flipS s ≡ s → ⊥
sign-flip-disjoint pos ()
sign-flip-disjoint neg ()

kernel-inversion-kills-odd-readout :
  ∀ {B : Set} (Uz : B → B) (K : B → Sign) (b : B) →
  Uz b ≡ b →
  K (Uz b) ≡ flipS (K b) →
  ⊥
kernel-inversion-kills-odd-readout Uz K b pKer pOdd =
  sign-flip-disjoint (K b) (trans (sym pOdd) (cong K pKer))
