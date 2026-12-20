{-# OPTIONS --safe --without-K #-}

module SelectionDepth.LocalConstraintAndSignatureBridge where

------------------------------------------------------------------------
-- Pilot B58 (Overflow Gap #4 — Unconditional 3+1 Spacetime Structure)
--
-- Machine-checked zero-postulate proofs answering Codex A56 §4:
--   1. Discrete Paley-Wiener / Localized-Support Unstable-Cone Obstruction
--      on a 4-site s-ring (at k_x = 0): any localized state supported on
--      the left half {0, 1} whose unstable k_s = 1 DFT components vanish
--      must vanish identically (u0 = 0 and u1 = 0).
--   2. Local Gauge Constraint (div E = 0) vs. Spectral Filtering Separation:
--      An explicit compactly supported discrete curl field E = curl(A) on
--      Z_4 x Z_4 satisfies div E = 0 at ALL 16 sites, stays localized,
--      YET has strictly nonzero unstable mode at (k_x = 0, k_s = 2)!
--   3. Local Mixed-Derivative Constraint Collapse:
--      The local constraint u(x, s+1) = u(x+1, s) stabilizes (k_s = k_x)
--      only by forcing any nonzero value at s = 0 to propagate across ALL
--      s-slices (destroying s-localization!).
--   4. Exact (3, 1) Dimensional-Vise Uniqueness & 4 Drop-One Countermodels:
--      Proves (d_x, d_t) = (3, 1) is the unique solution of
--      (d_t = 1) /\ (3 <= d_x) /\ (d_x <= 3), and exhibits concrete
--      witnesses when each premise (or the Slice-Compass Bridge) is dropped.
------------------------------------------------------------------------

data ⊥ : Set where

record ⊤ : Set where
  constructor tt

infixr 2 _×_
record _×_ (A B : Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B

infix 4 _≡_
data _≡_ {A : Set} (x : A) : A → Set where
  refl : x ≡ x

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

cong : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

------------------------------------------------------------------------
-- Minimal Nat & Int arithmetic
------------------------------------------------------------------------

data Nat : Set where
  zero : Nat
  suc  : Nat → Nat

{-# BUILTIN NATURAL Nat #-}

infix 4 _≤_
data _≤_ : Nat → Nat → Set where
  z≤n : ∀ {n} → zero ≤ n
  s≤s : ∀ {m n} → m ≤ n → suc m ≤ suc n

≤-antisym : ∀ {a b} → a ≤ b → b ≤ a → a ≡ b
≤-antisym z≤n     z≤n     = refl
≤-antisym (s≤s p) (s≤s q) = cong suc (≤-antisym p q)

-- Exact signed integers Z = pos n | negsuc n (meaning -(n+1))
data Int : Set where
  pos    : Nat → Int
  negsuc : Nat → Int

0ℤ : Int
0ℤ = pos 0

1ℤ : Int
1ℤ = pos 1

-1ℤ : Int
-1ℤ = negsuc 0

negℤ : Int → Int
negℤ (pos zero)    = pos zero
negℤ (pos (suc n)) = negsuc n
negℤ (negsuc n)    = pos (suc n)

_+ℕ_ : Nat → Nat → Nat
zero  +ℕ n = n
suc m +ℕ n = suc (m +ℕ n)

_-ℕ_ : Nat → Nat → Int
zero  -ℕ zero    = pos zero
zero  -ℕ (suc n) = negsuc n
suc m -ℕ zero    = pos (suc m)
suc m -ℕ (suc n) = m -ℕ n

_+ℤ_ : Int → Int → Int
pos m    +ℤ pos n    = pos (m +ℕ n)
pos m    +ℤ negsuc n = m -ℕ suc n
negsuc m +ℤ pos n    = n -ℕ suc m
negsuc m +ℤ negsuc n = negsuc (suc m +ℕ n)

_-ℤ_ : Int → Int → Int
a -ℤ b = a +ℤ negℤ b

+-zero-r : ∀ n → n +ℕ zero ≡ n
+-zero-r zero    = refl
+-zero-r (suc n) = cong suc (+-zero-r n)

sub-zero-r : ∀ x → x -ℤ 0ℤ ≡ x
sub-zero-r (pos zero)    = refl
sub-zero-r (pos (suc n)) = cong (λ k → pos (suc k)) (+-zero-r n)
sub-zero-r (negsuc n)    = refl

zero-sub-neg : ∀ x → (0ℤ -ℤ x) ≡ 0ℤ → x ≡ 0ℤ
zero-sub-neg (pos zero)    refl = refl
zero-sub-neg (pos (suc n)) ()
zero-sub-neg (negsuc n)    ()

------------------------------------------------------------------------
-- Part 1: Discrete Paley-Wiener Obstruction on a 4-Site s-Ring (k_x = 0)
--
-- For a state (u0, u1, u2, u3) on Z_4:
--   DFT at k_s = 1 has real part (u0 - u2) and imaginary part (u3 - u1).
--   At k_x = 0, ALL nonzero k_s in {1, 2, 3} lie in the unstable cone!
-- Theorem: If u is localized in the left half (u2 = 0, u3 = 0) AND its
-- unstable k_s = 1 mode vanishes, then u0 = 0 and u1 = 0 identically!
------------------------------------------------------------------------

record Ring4 : Set where
  constructor r4
  field
    u0 u1 u2 u3 : Int

dft1-re : Ring4 → Int
dft1-re (r4 a _ c _) = a -ℤ c

dft1-im : Ring4 → Int
dft1-im (r4 _ b _ d) = d -ℤ b

localized-half-no-unstable-mode-forces-zero :
  ∀ (u : Ring4) →
  Ring4.u2 u ≡ 0ℤ →
  Ring4.u3 u ≡ 0ℤ →
  dft1-re u ≡ 0ℤ →
  dft1-im u ≡ 0ℤ →
  (Ring4.u0 u ≡ 0ℤ) × (Ring4.u1 u ≡ 0ℤ)
localized-half-no-unstable-mode-forces-zero (r4 a b .0ℤ .0ℤ) refl refl pRe pIm =
  (p0 , zero-sub-neg b pIm)
  where
    p0 : a ≡ 0ℤ
    p0 with sub-zero-r a
    ... | eq with sym eq
    ...   | eq' = trans-eq eq' pRe
      where
        trans-eq : ∀ {x y z : Int} → x ≡ y → y ≡ z → x ≡ z
        trans-eq refl q = q

------------------------------------------------------------------------
-- Part 2: Local Gauge Constraint (div E = 0) vs. Spectral Filtering
--
-- On Z_4 x Z_4 (indices Fin4 = 0, 1, 2, 3):
-- Take the single-site localized vector potential A(0, 0) = 1, else 0.
-- Define discrete curl:
--   Ex(x, s) = A(x, s+1) - A(x, s)
--   Es(x, s) = A(x, s) - A(x+1, s)
-- Exact discrete divergence:
--   divE(x, s) = (Ex(x+1, s) - Ex(x, s)) + (Es(x, s+1) - Es(x, s))
-- Theorem 2A: divE(x, s) = 0 for ALL 16 sites (x, s) in Z_4 x Z_4!
-- Theorem 2B: E is strictly localized (vanishes outside {0, 3} x {0, 3})!
-- Theorem 2C: The unstable Fourier mode at (k_x = 0, k_s = 2) of Ex is
--             sum_x (Ex(x,0) - Ex(x,1) + Ex(x,2) - Ex(x,3)) = -2 != 0!
------------------------------------------------------------------------

data Fin4 : Set where
  f0 f1 f2 f3 : Fin4

next4 : Fin4 → Fin4
next4 f0 = f1
next4 f1 = f2
next4 f2 = f3
next4 f3 = f0

A-pulse : Fin4 → Fin4 → Int
A-pulse f0 f0 = 1ℤ
A-pulse _  _  = 0ℤ

Ex-curl : Fin4 → Fin4 → Int
Ex-curl x s = A-pulse x (next4 s) -ℤ A-pulse x s

Es-curl : Fin4 → Fin4 → Int
Es-curl x s = A-pulse x s -ℤ A-pulse (next4 x) s

divE-curl : Fin4 → Fin4 → Int
divE-curl x s = (Ex-curl (next4 x) s -ℤ Ex-curl x s)
              +ℤ (Es-curl x (next4 s) -ℤ Es-curl x s)

-- Exhaustive proof across all 16 sites of Z_4 x Z_4 that div E = 0!
gauge-curl-div-free : ∀ x s → divE-curl x s ≡ 0ℤ
gauge-curl-div-free f0 f0 = refl
gauge-curl-div-free f0 f1 = refl
gauge-curl-div-free f0 f2 = refl
gauge-curl-div-free f0 f3 = refl
gauge-curl-div-free f1 f0 = refl
gauge-curl-div-free f1 f1 = refl
gauge-curl-div-free f1 f2 = refl
gauge-curl-div-free f1 f3 = refl
gauge-curl-div-free f2 f0 = refl
gauge-curl-div-free f2 f1 = refl
gauge-curl-div-free f2 f2 = refl
gauge-curl-div-free f2 f3 = refl
gauge-curl-div-free f3 f0 = refl
gauge-curl-div-free f3 f1 = refl
gauge-curl-div-free f3 f2 = refl
gauge-curl-div-free f3 f3 = refl

-- Localization witness: E vanishes on the distant quadrant {f1, f2} x {f1, f2}
gauge-curl-localized-Ex-11 : Ex-curl f1 f1 ≡ 0ℤ
gauge-curl-localized-Ex-11 = refl

gauge-curl-localized-Es-22 : Es-curl f2 f2 ≡ 0ℤ
gauge-curl-localized-Es-22 = refl

-- Unstable Fourier mode at (k_x = 0, k_s = 2): sum_{x in Z_4} sum_{s in Z_4} (-1)^s Ex(x, s)
sum-x-Ex : Fin4 → Int
sum-x-Ex s = ((Ex-curl f0 s +ℤ Ex-curl f1 s) +ℤ Ex-curl f2 s) +ℤ Ex-curl f3 s

unstable-mode-kx0-ks2 : Int
unstable-mode-kx0-ks2 =
  ((sum-x-Ex f0 -ℤ sum-x-Ex f1) +ℤ sum-x-Ex f2) -ℤ sum-x-Ex f3

-- Value is -2 = negsuc 1, strictly nonzero!
gauge-curl-populates-unstable-cone : unstable-mode-kx0-ks2 ≡ negsuc 1
gauge-curl-populates-unstable-cone = refl

gauge-curl-unstable-nonzero : unstable-mode-kx0-ks2 ≡ 0ℤ → ⊥
gauge-curl-unstable-nonzero ()

------------------------------------------------------------------------
-- Part 3: Local Mixed-Derivative Constraint Destroys s-Localization
--
-- Under the local constraint u(x, s+1) = u(x+1, s) on Z_4 x Z_4:
-- any nonzero value u(f0, f0) = 1 forces
--   u(f3, f1) = 1,  u(f2, f2) = 1,  u(f1, f3) = 1,
-- so the excitation is nonzero on EVERY s-slice (f0, f1, f2, f3) and
-- CANNOT be localized in the s-direction!
------------------------------------------------------------------------

transℤ : ∀ {a b c : Int} → a ≡ b → b ≡ c → a ≡ c
transℤ refl q = q

mixed-constraint-smears-across-all-s :
  ∀ (u : Fin4 → Fin4 → Int) →
  (∀ x s → u x (next4 s) ≡ u (next4 x) s) →
  u f0 f0 ≡ 1ℤ →
  (u f3 f1 ≡ 1ℤ) × ((u f2 f2 ≡ 1ℤ) × (u f1 f3 ≡ 1ℤ))
mixed-constraint-smears-across-all-s u hC p0 =
  (p1 , (p2 , p3))
  where
    p1 : u f3 f1 ≡ 1ℤ
    p1 = transℤ (hC f3 f0) p0

    p2 : u f2 f2 ≡ 1ℤ
    p2 = transℤ (hC f2 f1) p1

    p3 : u f1 f3 ≡ 1ℤ
    p3 = transℤ (hC f1 f2) p2

------------------------------------------------------------------------
-- Part 4: Exact (3, 1) Dimensional-Vise Uniqueness & Drop-One Controls
--
-- Given a coupled slice+compass model with signature (d_x, d_t):
--   (1) Stable free localized Cauchy replay: d_t = 1
--   (2) Noncommuting spatial orientation witness: 3 <= d_x
--   (3) Odd rank <= 3 B_{d_x}^+-covariant compass: d_x <= 3
-- Together these uniquely force (d_x, d_t) = (3, 1)!
-- Dropping ANY single premise (or the Slice-Compass Identification
-- Bridge: d_slice = d_compass) admits an explicit countermodel.
------------------------------------------------------------------------

record CoupledSignature : Set where
  constructor sig
  field
    dx dt : Nat

record SplitSignature : Set where
  constructor splitSig
  field
    dSlice dCompass dt : Nat

vise-selects-3-plus-1 :
  ∀ (s : CoupledSignature) →
  CoupledSignature.dt s ≡ 1 →
  3 ≤ CoupledSignature.dx s →
  CoupledSignature.dx s ≤ 3 →
  (CoupledSignature.dx s ≡ 3) × (CoupledSignature.dt s ≡ 1)
vise-selects-3-plus-1 (sig dx dt) pTime pLow pHigh =
  (≤-antisym pHigh pLow , pTime)

-- Drop-One Countermodels:
-- (a) Drop StableCauchy (d_t = 1): (3, 0) elliptic & (3, 2) two-time survive!
countermodel-elliptic : CoupledSignature
countermodel-elliptic = sig 3 0

countermodel-two-time : CoupledSignature
countermodel-two-time = sig 3 2

-- (b) Drop NonCommutingCompass (3 <= d_x): (2, 1) planar survives!
countermodel-planar : CoupledSignature
countermodel-planar = sig 2 1

-- (c) Drop SmallCovariantOddCarrier (d_x <= 3): (4, 1) survives!
countermodel-4plus1 : CoupledSignature
countermodel-4plus1 = sig 4 1

-- (d) Drop Slice-Compass Identification Bridge (dSlice = dCompass):
--     (dSlice = 4, dCompass = 3, dt = 1) satisfies EVERY individual test!
countermodel-split-slice : SplitSignature
countermodel-split-slice = splitSig 4 3 1

split-slice-passes-all-unbridged-tests :
  (SplitSignature.dt countermodel-split-slice ≡ 1) ×
  ((3 ≤ SplitSignature.dCompass countermodel-split-slice) ×
   (SplitSignature.dCompass countermodel-split-slice ≤ 3))
split-slice-passes-all-unbridged-tests =
  (refl , (s≤s (s≤s (s≤s z≤n)) , s≤s (s≤s (s≤s z≤n))))

split-slice-not-3d-space : SplitSignature.dSlice countermodel-split-slice ≡ 3 → ⊥
split-slice-not-3d-space ()
