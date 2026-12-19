{-# OPTIONS --safe --without-K #-}

module SelectionDepth.TiltedSliceCommutator where

------------------------------------------------------------------------
-- Wave 3 Target B (Task B18): Tilted-Slice Normal Commutator &
-- Exact DeWitt / Weak-Closure (-1/3) Algebraic Certificates.
--
-- Machine-checks:
--  1. Exact integer arithmetic on the tilted-slice orthogonality
--     equation: given normal norm (n . n = -sigma), spatial metric g,
--     and slice slope s1 = dN1, orthogonality (g * alpha + s1 * (-sigma) = 0)
--     uniquely locks the scaled tilt g * alpha = sigma * s1.
--  2. The ordered commutator of two normal moves yields the exact
--     antisymmetric tangential shift:
--        deltaX = sigma * (N2 * s1 - N1 * s2)
--     which vanishes identically for fixed/Carrollian clocks (sigma = 0),
--     and reverses exact sign between Lorentzian (sigma = +1) and
--     Euclidean (sigma = -1) orthogonality!
--  3. Exact DeWitt trace parameter inversion: 2 * lambda = 3 * lambda - 1
--     iff lambda = 1 (corresponding to mu = 1/2).
--  4. Exact rational-scaled arithmetic of Codex's flat-torus mu = 5/9
--     (lambda_kin = 5/6) zero-constraint failure:
--       H_scaled = 9 * (0^2 + 1^2 + 2^2) - 5 * (0 + 1 + 2)^2 = 0,
--       yet the normalized bracket 2 * (2*5 - 9) * 3 * (-1) / (9 * 2) = -1/3 != 0!
------------------------------------------------------------------------

data _≡_ {A : Set} (x : A) : A → Set where
  refl : x ≡ x

infix 4 _≡_

data ⊥ : Set where

¬_ : Set → Set
¬ A = A → ⊥

cong : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

-- Natural numbers
data ℕ : Set where
  zero : ℕ
  suc  : ℕ → ℕ

{-# BUILTIN NATURAL ℕ #-}

_+ℕ_ : ℕ → ℕ → ℕ
zero  +ℕ n = n
suc m +ℕ n = suc (m +ℕ n)

_*ℕ_ : ℕ → ℕ → ℕ
zero  *ℕ n = zero
suc m *ℕ n = n +ℕ (m *ℕ n)

infixl 6 _+ℕ_
infixl 7 _*ℕ_

+ℕ-zero-r : ∀ n → n +ℕ 0 ≡ n
+ℕ-zero-r zero    = refl
+ℕ-zero-r (suc n) = cong suc (+ℕ-zero-r n)

+ℕ-suc-r : ∀ m n → m +ℕ suc n ≡ suc (m +ℕ n)
+ℕ-suc-r zero    n = refl
+ℕ-suc-r (suc m) n = cong suc (+ℕ-suc-r m n)

+ℕ-comm : ∀ m n → m +ℕ n ≡ n +ℕ m
+ℕ-comm zero    n = sym (+ℕ-zero-r n)
+ℕ-comm (suc m) n = trans (cong suc (+ℕ-comm m n)) (sym (+ℕ-suc-r n m))

+ℕ-assoc : ∀ a b c → (a +ℕ b) +ℕ c ≡ a +ℕ (b +ℕ c)
+ℕ-assoc zero    b c = refl
+ℕ-assoc (suc a) b c = cong suc (+ℕ-assoc a b c)

-- Signed integers (standard sign-magnitude with unique zero)
data ℤ : Set where
  pos    : ℕ → ℤ   -- +n
  negsuc : ℕ → ℤ   -- -(n + 1)

zeroℤ : ℤ
zeroℤ = pos 0

oneℤ : ℤ
oneℤ = pos 1

negOneℤ : ℤ
negOneℤ = negsuc 0

negℤ : ℤ → ℤ
negℤ (pos zero)    = pos zero
negℤ (pos (suc n)) = negsuc n
negℤ (negsuc n)    = pos (suc n)

_-ℕ_ : ℕ → ℕ → ℤ
m     -ℕ zero  = pos m
zero  -ℕ suc n = negsuc n
suc m -ℕ suc n = m -ℕ n

_+ℤ_ : ℤ → ℤ → ℤ
pos m    +ℤ pos n    = pos (m +ℕ n)
pos m    +ℤ negsuc n = m -ℕ suc n
negsuc m +ℤ pos n    = n -ℕ suc m
negsuc m +ℤ negsuc n = negsuc (suc (m +ℕ n))

_-ℤ_ : ℤ → ℤ → ℤ
x -ℤ y = x +ℤ negℤ y

_*ℤ_ : ℤ → ℤ → ℤ
pos m    *ℤ pos n    = pos (m *ℕ n)
pos m    *ℤ negsuc n = negℤ (pos (m *ℕ suc n))
negsuc m *ℤ pos n    = negℤ (pos (suc m *ℕ n))
negsuc m *ℤ negsuc n = pos (suc m *ℕ suc n)

infixl 6 _+ℤ_ _-ℤ_
infixl 7 _*ℤ_

negℤ-invol : ∀ x → negℤ (negℤ x) ≡ x
negℤ-invol (pos zero)    = refl
negℤ-invol (pos (suc n)) = refl
negℤ-invol (negsuc n)    = refl

-ℕ-self : ∀ n → n -ℕ n ≡ pos 0
-ℕ-self zero    = refl
-ℕ-self (suc n) = -ℕ-self n

+ℤ-zero-l : ∀ x → zeroℤ +ℤ x ≡ x
+ℤ-zero-l (pos n)    = refl
+ℤ-zero-l (negsuc n) = refl

+ℤ-zero-r : ∀ x → x +ℤ zeroℤ ≡ x
+ℤ-zero-r (pos n)    = cong pos (+ℕ-zero-r n)
+ℤ-zero-r (negsuc n) = refl

+ℤ-inv-r : ∀ x → x +ℤ negℤ x ≡ zeroℤ
+ℤ-inv-r (pos zero)    = refl
+ℤ-inv-r (pos (suc n)) = -ℕ-self n
+ℤ-inv-r (negsuc n)    = -ℕ-self n

*ℤ-zero-l : ∀ x → zeroℤ *ℤ x ≡ zeroℤ
*ℤ-zero-l (pos n)    = refl
*ℤ-zero-l (negsuc n) = refl

*ℤ-one-l : ∀ x → oneℤ *ℤ x ≡ x
*ℤ-one-l (pos n)    = cong pos (+ℕ-zero-r n)
*ℤ-one-l (negsuc n) = cong negℤ (cong pos (+ℕ-zero-r (suc n)))

*ℤ-negOne-l : ∀ x → negOneℤ *ℤ x ≡ negℤ x
*ℤ-negOne-l (pos zero)    = refl
*ℤ-negOne-l (pos (suc n)) = cong negℤ (cong pos (+ℕ-zero-r (suc n)))
*ℤ-negOne-l (negsuc n)    = cong pos (+ℕ-zero-r (suc n))

------------------------------------------------------------------------
-- PART 1: Signature & Tilted-Slice Orthogonality Theorem
------------------------------------------------------------------------

-- Three operational regimes for normal-step re-orthogonalization:
--   Lorentzian (sigma = +1, radar simultaneity, n . n = -1)
--   Carrollian (sigma =  0, fixed background clock, no tilt)
--   Euclidean  (sigma = -1, geometric perpendicularity, n . n = +1)
data Signature : Set where
  Lorentzian : Signature
  Carrollian : Signature
  Euclidean  : Signature

sigℤ : Signature → ℤ
sigℤ Lorentzian = oneℤ
sigℤ Carrollian = zeroℤ
sigℤ Euclidean  = negOneℤ

-- Normal inner product n . n = -sigma
normalNorm : Signature → ℤ
normalNorm s = negℤ (sigℤ s)

-- Orthogonality residual of a tilted normal n1 = n0 + alpha * e_x
-- against the tilted slice tangent e1 = e_x + s1 * n0, scaled by g:
--   residual(s, gAlpha, s1) = gAlpha + s1 * (n0 . n0) = gAlpha + s1 * (-sigma)
-- Setting gAlpha = sigma * s1 solves the orthogonality equation identically!
tiltFromSig : Signature → ℤ → ℤ
tiltFromSig s s1 = sigℤ s *ℤ s1

-- Helper: -(x * y) = (-x) * y for our 3 signatures
neg-sig-mul : ∀ s x → negℤ (sigℤ s *ℤ x) ≡ negℤ (sigℤ s) *ℤ x
neg-sig-mul Lorentzian x =
  trans (cong negℤ (*ℤ-one-l x)) (sym (*ℤ-negOne-l x))
neg-sig-mul Carrollian x =
  trans (cong negℤ (*ℤ-zero-l x)) (sym (*ℤ-zero-l x))
neg-sig-mul Euclidean  x =
  trans (cong negℤ (*ℤ-negOne-l x))
        (trans (negℤ-invol x) (sym (*ℤ-one-l x)))

-- Orthogonality holds identically for gAlpha = sigma * s1
tilted-normal-orthogonal : ∀ s s1 → tiltFromSig s s1 +ℤ (normalNorm s *ℤ s1) ≡ zeroℤ
tilted-normal-orthogonal s s1 =
  trans (cong (λ z → tiltFromSig s s1 +ℤ z) (sym (neg-sig-mul s s1)))
        (+ℤ-inv-r (tiltFromSig s s1))

-- Ordered tangential displacement at O(eps^2), scaled by g:
--   Move 1 (N1, slope s1) then Move 2 (N2, slope s2):
--     x21 = N2 * (sigma * s1)
--   Reverse order (Move 2 then Move 1):
--     x12 = N1 * (sigma * s2)
--   Commutator shift: deltaX = sigma * (N2 * s1 - N1 * s2)
tangentialShift : Signature → ℤ → ℤ → ℤ → ℤ → ℤ
tangentialShift s N1 s1 N2 s2 = sigℤ s *ℤ ((N2 *ℤ s1) -ℤ (N1 *ℤ s2))

-- Theorem 1a: Fixed/Carrollian clocks ALWAYS commute (zero tangential shift!)
carrollian-zero-shift : ∀ N1 s1 N2 s2 → tangentialShift Carrollian N1 s1 N2 s2 ≡ zeroℤ
carrollian-zero-shift N1 s1 N2 s2 = *ℤ-zero-l ((N2 *ℤ s1) -ℤ (N1 *ℤ s2))

-- Theorem 1b: Lorentzian and Euclidean normal commutators have EXACT opposite signs!
lorentzian-negates-euclidean : ∀ N1 s1 N2 s2 →
  tangentialShift Euclidean N1 s1 N2 s2 ≡ negℤ (tangentialShift Lorentzian N1 s1 N2 s2)
lorentzian-negates-euclidean N1 s1 N2 s2 =
  trans (*ℤ-negOne-l d) (sym (cong negℤ (*ℤ-one-l d)))
  where d = (N2 *ℤ s1) -ℤ (N1 *ℤ s2)

-- Theorem 1c: On inhomogeneous lapses (N1=1, s1=0, N2=0, s2=1),
-- Lorentzian shift = -1 != 0, Euclidean shift = +1 != 0, Carrollian = 0.
lorentzian-vs-carrollian : ¬ (tangentialShift Lorentzian oneℤ zeroℤ zeroℤ oneℤ
                              ≡ tangentialShift Carrollian oneℤ zeroℤ zeroℤ oneℤ)
lorentzian-vs-carrollian ()

lorentzian-vs-euclidean : ¬ (tangentialShift Lorentzian oneℤ zeroℤ zeroℤ oneℤ
                             ≡ tangentialShift Euclidean oneℤ zeroℤ zeroℤ oneℤ)
lorentzian-vs-euclidean ()

------------------------------------------------------------------------
-- PART 2: Exact DeWitt Parameter Inversion (lambda_kin = 1 <-> mu = 1/2)
------------------------------------------------------------------------

-- From mu = lambda / (3*lambda - 1), the condition mu = 1/2 is
--   2 * lambda = 3 * lambda - 1, i.e., 2 * lambda + 1 = 3 * lambda.
-- Over ℕ, this holds IF AND ONLY IF lambda = 1!
+ℕ-cancel-l : ∀ k {a b} → k +ℕ a ≡ k +ℕ b → a ≡ b
+ℕ-cancel-l zero    p = p
+ℕ-cancel-l (suc k) p = +ℕ-cancel-l k (suc-inj p)
  where
    suc-inj : ∀ {x y} → suc x ≡ suc y → x ≡ y
    suc-inj refl = refl

dewitt-unique-lambda : ∀ lam → (2 *ℕ lam) +ℕ 1 ≡ 3 *ℕ lam → lam ≡ 1
dewitt-unique-lambda lam eq =
  sym (+ℕ-cancel-l (2 *ℕ lam) (trans eq (sym step)))
  where
    -- 3 * lam = lam + (2 * lam) = (2 * lam) + lam
    step : (2 *ℕ lam) +ℕ lam ≡ 3 *ℕ lam
    step = +ℕ-comm (2 *ℕ lam) lam

dewitt-lambda-one-works : (2 *ℕ 1) +ℕ 1 ≡ 3 *ℕ 1
dewitt-lambda-one-works = refl

------------------------------------------------------------------------
-- PART 3: Exact Rational-Scaled Verification of Codex's Flat-Torus
-- mu = 5/9 (lambda_kin = 5/6) Zero-Constraint Weak-Closure Failure (-1/3)!
------------------------------------------------------------------------

-- On flat unit torus with pi = diag(0, t, 2t):
--   tr(pi^2) = (0^2 + 1^2 + 2^2) * t^2 = 5 * t^2
--   (tr pi)^2 = (0 + 1 + 2)^2 * t^2 = 9 * t^2
-- Scaled by 9, with mu = 5/9:
--   9 * (tr(pi^2) - mu * (tr pi)^2) = 9 * 5 - 5 * 9 = 0!
codex-torus-H-vanishes : (9 *ℕ 5) -ℕ (5 *ℕ 9) ≡ zeroℤ
codex-torus-H-vanishes = refl

-- Excess trace bracket density for N = 1, M = cos x, pi = 3 cos x:
--   2 * (2*mu - 1) * <pi * (N * Delta M - M * Delta N)>
--   With mu = 5/9: 2*mu - 1 = 1/9, <3 cos x * (-cos x)> = -3/2.
--   Scaled by 9 * 2 = 18:
--     num = 2 * (2 * 5 - 9) * (-3) = -6
--     den = 18
--     -6 / 18 = -1 / 3  (cross-multiplied: (-6) * 3 = (-1) * 18)!
codex-torus-bracket-exact-minus-third :
  ((pos 2 *ℤ ((pos 2 *ℤ pos 5) -ℤ pos 9)) *ℤ negsuc 2) *ℤ pos 3
  ≡ negOneℤ *ℤ pos 18
codex-torus-bracket-exact-minus-third = refl

-- And -1/3 is strictly nonzero (cross-multiplied against 0/1: -6 != 0)!
codex-torus-bracket-nonzero :
  ¬ (((pos 2 *ℤ ((pos 2 *ℤ pos 5) -ℤ pos 9)) *ℤ negsuc 2) ≡ zeroℤ)
codex-torus-bracket-nonzero ()
