{-# OPTIONS --safe --without-K #-}

-- Probe #3: Why do uncommitted alternatives obey complex linear interference?
-- Machine-checked algebraic obstructions and bridge theorems sitting directly
-- beside SelectionDepth.NaturalProbability (Agda 2.8.0, --safe --without-K,
-- zero postulates, no external libraries).
--
-- Proves four sharp results:
--   1. In ANY zerosumfree integral semiring (instantiated for Boolean
--      possibility Bool and multiplicity counting Nat), NO 2x2 mixing matrix
--      with all four entries nonzero can cancel an off-diagonal entry of H^2.
--      Thus even a single reversible half-step (Hadamard / sqrt(NOT)) strictly
--      forces destructive interference (additive cancellation).
--   2. Over signed integers Int, the explicit scaled Hadamard matrix
--      H = ((1, 1), (1, -1)) has all entries nonzero and satisfies (H^2)_10 = 0
--      and H^2 = 2I (constructive witness of reversible destructive interference).
--   3. Even in a groupoid with serial path inverses (modeled by Int loops),
--      truncating parallel path families to Boolean existence is zerosumfree
--      and admits NO parallel cancellation (honest separation between bare
--      HoTT paths and linear superposition).
--   4. Exact local-tomography algebra on two 2-level systems over a division
--      ring of real dimension beta: (2 + beta)^2 = 4 + 6*beta holds IF AND ONLY
--      IF beta = 0 (classical, excluded by Theorem 1) or beta = 2 (complex C).
--      Real QM (beta = 1) has a strict 1-parameter blind spot; beta >= 3 fails.

module SelectionDepth.AmplitudeBridge where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)

data ⊥ : Set where

⊥-elim : ∀ {A : Set} → ⊥ → A
⊥-elim ()

¬_ : Set → Set
¬ A = A → ⊥

infixr 1 _⊎_
data _⊎_ (A B : Set) : Set where
  inl : A → A ⊎ B
  inr : B → A ⊎ B

infixr 2 _×_
record _×_ (A B : Set) : Set where
  constructor _,_
  field
    proj₁ : A
    proj₂ : B

private
  sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
  sym refl = refl

  trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
  trans refl q = q

  cong : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
  cong f refl = refl

------------------------------------------------------------------------
-- PART 1: Zerosumfree Integral Semirings Cannot Mix Reversibly
------------------------------------------------------------------------

-- A composition algebra for uncommitted routes:
--   - `_⊕_` combines parallel uncommitted routes to the same outcome
--   - `_⊗_` composes serial route segments
--   - `zsf` (zerosumfree): parallel routes cannot destructively cancel
--   - `no-zd` (integral): serial composition of nonzero routes stays nonzero
record PositiveAlgebra : Set₁ where
  field
    K     : Set
    zeroK : K
    oneK  : K
    _⊕_   : K → K → K
    _⊗_   : K → K → K
    zsf   : ∀ a b → a ⊕ b ≡ zeroK → a ≡ zeroK × b ≡ zeroK
    no-zd : ∀ a b → ¬ (a ≡ zeroK) → ¬ (b ≡ zeroK) → ¬ (a ⊗ b ≡ zeroK)

-- A 2x2 transition matrix over K
record Mat2 (K : Set) : Set where
  constructor mat2
  field
    m00 m01 m10 m11 : K

-- Theorem 1 (Half-Step / Hadamard Impossibility in ANY Positive Algebra):
-- If all four entries of a 2x2 mixing matrix H are nonzero (so H genuinely
-- mixes both pure states |0> and |1> across both alternatives), then the
-- off-diagonal entry (H^2)_10 = H_10*H_00 + H_11*H_10 can NEVER vanish!
-- Therefore reversible half-step mixing (e.g. H^2 = c*I) is impossible
-- without destructive interference (breaking zerosumfreeness).
half-step-impossible : (P : PositiveAlgebra) (H : Mat2 (PositiveAlgebra.K P)) →
  let open PositiveAlgebra P
      open Mat2 H
  in ¬ (m00 ≡ zeroK) →
     ¬ (m10 ≡ zeroK) →
     ¬ (m11 ≡ zeroK) →
     ¬ ((m10 ⊗ m00) ⊕ (m11 ⊗ m10) ≡ zeroK)
half-step-impossible P (mat2 m00 m01 m10 m11) nz00 nz10 nz11 cancel =
  no-zd m10 m00 nz10 nz00 (_×_.proj₁ (zsf (m10 ⊗ m00) (m11 ⊗ m10) cancel))
  where open PositiveAlgebra P

-- Corollary 1a: Instantiation for Boolean Possibility (Paper 0 bare A(H))
private
  _∨_ : Bool → Bool → Bool
  false ∨ b = b
  true  ∨ _ = true

  _∧_ : Bool → Bool → Bool
  false ∧ _ = false
  true  ∧ b = b

  bool-zsf : ∀ a b → a ∨ b ≡ false → a ≡ false × b ≡ false
  bool-zsf false false refl = refl , refl

  bool-no-zd : ∀ a b → ¬ (a ≡ false) → ¬ (b ≡ false) → ¬ (a ∧ b ≡ false)
  bool-no-zd false _ nz _ _ = nz refl
  bool-no-zd true false _ nz _ = nz refl
  bool-no-zd true true _ _ ()

BoolAlgebra : PositiveAlgebra
BoolAlgebra = record
  { K     = Bool
  ; zeroK = false
  ; oneK  = true
  ; _⊕_   = _∨_
  ; _⊗_   = _∧_
  ; zsf   = bool-zsf
  ; no-zd = bool-no-zd
  }

no-bool-hadamard : (H : Mat2 Bool) →
  ¬ (Mat2.m00 H ≡ false) → ¬ (Mat2.m10 H ≡ false) → ¬ (Mat2.m11 H ≡ false) →
  ¬ (((Mat2.m10 H ∧ Mat2.m00 H) ∨ (Mat2.m11 H ∧ Mat2.m10 H)) ≡ false)
no-bool-hadamard = half-step-impossible BoolAlgebra

-- Corollary 1b: Instantiation for Natural Multiplicity Counting (NaturalProbability)
private
  nat-zsf : ∀ a b → a + b ≡ 0 → a ≡ 0 × b ≡ 0
  nat-zsf zero zero refl = refl , refl

  nat-no-zd : ∀ a b → ¬ (a ≡ 0) → ¬ (b ≡ 0) → ¬ (a * b ≡ 0)
  nat-no-zd zero    _       nz _  _  = nz refl
  nat-no-zd (suc _) zero    _  nz _  = nz refl
  nat-no-zd (suc a) (suc b) _  _  eq = helper a b eq
    where
    -- (suc a) * (suc b) = (suc b) + a * (suc b) = suc (b + a * (suc b)) ≠ 0
    helper : ∀ x y → suc y + x * suc y ≡ 0 → ⊥
    helper _ _ ()

NatAlgebra : PositiveAlgebra
NatAlgebra = record
  { K     = Nat
  ; zeroK = 0
  ; oneK  = 1
  ; _⊕_   = _+_
  ; _⊗_   = _*_
  ; zsf   = nat-zsf
  ; no-zd = nat-no-zd
  }

no-nat-hadamard : (H : Mat2 Nat) →
  ¬ (Mat2.m00 H ≡ 0) → ¬ (Mat2.m10 H ≡ 0) → ¬ (Mat2.m11 H ≡ 0) →
  ¬ ((Mat2.m10 H * Mat2.m00 H + Mat2.m11 H * Mat2.m10 H) ≡ 0)
no-nat-hadamard = half-step-impossible NatAlgebra

------------------------------------------------------------------------
-- PART 2: Constructive Witness Over Signed Amplitudes (Destructive Interference)
------------------------------------------------------------------------

-- Minimal signed integers: pos n = +n, negsuc n = -(n + 1).
data Int : Set where
  pos    : Nat → Int
  negsuc : Nat → Int

private
  zeroI : Int
  zeroI = pos 0

  oneI : Int
  oneI = pos 1

  minusOneI : Int
  minusOneI = negsuc 0

  twoI : Int
  twoI = pos 2

  negI : Int → Int
  negI (pos zero)    = pos zero
  negI (pos (suc n)) = negsuc n
  negI (negsuc n)    = pos (suc n)

  subNat : Nat → Nat → Int
  subNat m       zero    = pos m
  subNat zero    (suc n) = negsuc n
  subNat (suc m) (suc n) = subNat m n

  addI : Int → Int → Int
  addI (pos m)    (pos n)    = pos (m + n)
  addI (pos m)    (negsuc n) = subNat m (suc n)
  addI (negsuc m) (pos n)    = subNat n (suc m)
  addI (negsuc m) (negsuc n) = negsuc (suc (m + n))

  mulI : Int → Int → Int
  mulI (pos m)    (pos n)    = pos (m * n)
  mulI (pos zero) (negsuc _) = pos zero
  mulI (pos (suc m)) (negsuc n) = negI (pos (suc m * suc n))
  mulI (negsuc _) (pos zero) = pos zero
  mulI (negsuc m) (pos (suc n)) = negI (pos (suc m * suc n))
  mulI (negsuc m) (negsuc n) = pos (suc m * suc n)

-- Scaled Hadamard matrix H = ((1, 1), (1, -1)) over Int:
hadamard : Mat2 Int
hadamard = mat2 oneI oneI oneI minusOneI

-- Theorem 2 (Reversible Mixing Witness via Destructive Interference):
-- All four entries of H are nonzero, yet H^2 = 2I (both off-diagonal entries
-- cancel identically to zero, while both diagonal entries sum to +2).
hadamard-nonzero-entries :
  ¬ (Mat2.m00 hadamard ≡ zeroI) ×
  ¬ (Mat2.m01 hadamard ≡ zeroI) ×
  ¬ (Mat2.m10 hadamard ≡ zeroI) ×
  ¬ (Mat2.m11 hadamard ≡ zeroI)
hadamard-nonzero-entries = (λ ()) , (λ ()) , (λ ()) , (λ ())

hadamard-sq-00 : addI (mulI oneI oneI) (mulI oneI oneI) ≡ twoI
hadamard-sq-00 = refl

hadamard-sq-01 : addI (mulI oneI oneI) (mulI oneI minusOneI) ≡ zeroI
hadamard-sq-01 = refl

hadamard-sq-10 : addI (mulI oneI oneI) (mulI minusOneI oneI) ≡ zeroI
hadamard-sq-10 = refl

hadamard-sq-11 : addI (mulI oneI oneI) (mulI minusOneI minusOneI) ≡ twoI
hadamard-sq-11 = refl

------------------------------------------------------------------------
-- PART 3: Honest Separation — Serial Groupoid Inverses ≠ Parallel Interference
------------------------------------------------------------------------

-- Even when a single path space has group inverses (like π₁(S¹) ≅ Int,
-- where serial composition `addI p (negI p) = zeroI` cancels), the bare
-- propositional existence ("is there at least one path?") of a parallel
-- union `A ⊎ B` still collapses to Boolean `∨` (zerosumfree!):
-- two nonempty parallel path families NEVER cancel into empty (⊥).
nonempty-union-no-cancellation : ∀ {A B : Set} → A → B → ¬ (¬ (A ⊎ B))
nonempty-union-no-cancellation a _ empty = empty (inl a)

-- Concrete serial inverse in the loop group Int:
serial-loop-cancels : addI oneI (negI oneI) ≡ zeroI
serial-loop-cancels = refl

------------------------------------------------------------------------
-- PART 4: Exact Local-Tomography Classification (Forces β = 2, Complex C)
------------------------------------------------------------------------

-- For a 2-level system over a division ring of real dimension β:
--   single-system parameter count: K₁(β) = 2 + β - 1 = 1 + β  (so K₁ + 1 = 2 + β)
--   two-system Hermitian parameter count: K₂(β) = 4 + 6*β - 1 (so K₂ + 1 = 4 + 6*β)
-- Exact local tomography requires: (K₁ + 1)² = K₂ + 1, i.e., (2 + β)² = 4 + 6*β.
LocalTomography2 : Nat → Set
LocalTomography2 β = (2 + β) * (2 + β) ≡ 4 + 6 * β

-- Classical (β = 0) satisfies local tomography, but is killed by Theorem 1
-- (no continuous / half-step reversible mixing!).
tomography-classical : LocalTomography2 0
tomography-classical = refl

-- Real Quantum Mechanics (β = 1) FAILS: (2+1)^2 = 9 ≠ 10 = 4 + 6*1
-- (strict 1-parameter holistic blind spot!).
tomography-real-fails : ¬ LocalTomography2 1
tomography-real-fails ()

-- Complex Quantum Mechanics (β = 2) SUCCEEDS: (2+2)^2 = 16 = 4 + 6*2!
tomography-complex-holds : LocalTomography2 2
tomography-complex-holds = refl

-- Quaternionic Quantum Mechanics (β = 4) FAILS: (2+4)^2 = 36 ≠ 28 = 4 + 6*4!
tomography-quaternionic-fails : ¬ LocalTomography2 4
tomography-quaternionic-fails ()

-- Theorem 4 (Exact Classification for ALL β : Nat):
-- LocalTomography2 β holds IF AND ONLY IF β ≡ 0 (classical) or β ≡ 2 (complex C).
-- Combined with Theorem 1 (reversible mixing requires β > 0), β = 2 (C) is UNIQUE!
private
  add-cancel-l : ∀ k {a b : Nat} → k + a ≡ k + b → a ≡ b
  add-cancel-l zero    eq = eq
  add-cancel-l (suc k) eq = add-cancel-l k (suc-inj eq)
    where
    suc-inj : ∀ {x y} → suc x ≡ suc y → x ≡ y
    suc-inj refl = refl

  +-assoc : ∀ a b c → (a + b) + c ≡ a + (b + c)
  +-assoc zero    _ _ = refl
  +-assoc (suc a) b c = cong suc (+-assoc a b c)

  +-comm : ∀ a b → a + b ≡ b + a
  +-comm zero    zero    = refl
  +-comm zero    (suc b) = cong suc (+-comm zero b)
  +-comm (suc a) zero    = cong suc (+-comm a zero)
  +-comm (suc a) (suc b) =
    cong suc (trans (+-comm a (suc b)) (trans (cong suc (sym (+-comm a b))) (+-comm (suc a) b)))

  *-distrib-r : ∀ a b c → (a + b) * c ≡ a * c + b * c
  *-distrib-r zero    _ _ = refl
  *-distrib-r (suc a) b c =
    trans (cong (c +_) (*-distrib-r a b c)) (sym (+-assoc c (a * c) (b * c)))

  *-comm-2 : ∀ k → k * 2 ≡ 2 * k
  *-comm-2 zero    = refl
  *-comm-2 (suc k) =
    trans (cong (2 +_) (*-comm-2 k))
      (trans (cong (λ t → suc (suc t)) refl)
        (sym (trans (cong suc (+-comm k (suc (k + 0))))
          (cong (λ t → suc (suc t)) (+-comm (k + 0) k)))))

  -- Simpler direct expansion for β = suc (suc (suc k)):
  -- LHS = (5 + k)*(5 + k) = 25 + 10k + k^2
  -- RHS = 4 + 6*(3 + k)   = 22 + 6k
  -- So LHS - RHS = 3 + 4k + k^2 ≥ 3 > 0!
  *-suc-r : ∀ a b → a * suc b ≡ a + a * b
  *-suc-r zero    _ = refl
  *-suc-r (suc a) b =
    cong suc (trans (cong (b +_) (*-suc-r a b))
      (trans (sym (+-assoc b a (a * b)))
        (trans (cong (_+ a * b) (+-comm b a))
          (+-assoc a b (a * b)))))

  +-zero-r : ∀ n → n + 0 ≡ n
  +-zero-r zero    = refl
  +-zero-r (suc n) = cong suc (+-zero-r n)

  *-distrib-l : ∀ a b c → a * (b + c) ≡ a * b + a * c
  *-distrib-l zero    _ _ = refl
  *-distrib-l (suc a) b c =
    trans (cong ((b + c) +_) (*-distrib-l a b c))
      (trans (+-assoc b c (a * b + a * c))
        (trans (cong (b +_)
          (trans (sym (+-assoc c (a * b) (a * c)))
            (trans (cong (_+ a * c) (+-comm c (a * b)))
              (+-assoc (a * b) c (a * c)))))
          (sym (+-assoc b (a * b) (c + a * c)))))

  *-comm : ∀ a b → a * b ≡ b * a
  *-comm zero    zero    = refl
  *-comm zero    (suc b) = *-comm zero b
  *-comm (suc a) b       = trans (cong (b +_) (*-comm a b)) (sym (*-suc-r b a))

  -- For β = 3 + k:
  --   LHS = (5 + k)*(5 + k) = 25 + 10*k + k*k = (22 + 6*k) + (3 + 4*k + k*k)
  --   RHS = 4 + 6*(3 + k)   = 22 + 6*k
  tomography-ge3-impossible : ∀ k → ¬ LocalTomography2 (suc (suc (suc k)))
  tomography-ge3-impossible k eq =
    absurd (add-cancel-l (22 + 6 * k) (trans (sym expand-lhs) (trans eq expand-rhs)))
    where
    rhs-simp : 4 + 6 * suc (suc (suc k)) ≡ 22 + 6 * k
    rhs-simp = cong (4 +_) (trans (*-distrib-l 6 3 k) refl)

    split-10k : 5 * k + 5 * k ≡ 6 * k + 4 * k
    split-10k =
      trans (sym (*-distrib-r 5 5 k))
        (*-distrib-r 6 4 k)

    expand-lhs : (5 + k) * (5 + k) ≡ (22 + 6 * k) + suc (2 + (4 * k + k * k))
    expand-lhs =
      trans (*-distrib-r 5 k (5 + k))
        (trans (cong (_+ k * (5 + k)) (*-distrib-l 5 5 k))
          (trans (cong ((25 + 5 * k) +_) (trans (*-distrib-l k 5 k) (cong (_+ k * k) (*-comm k 5))))
            (trans (+-assoc 25 (5 * k) (5 * k + k * k))
              (trans (cong (25 +_) (sym (+-assoc (5 * k) (5 * k) (k * k))))
                (trans (cong (25 +_) (cong (_+ k * k) split-10k))
                  (trans (cong (25 +_) (+-assoc (6 * k) (4 * k) (k * k)))
                    (trans (+-assoc 22 3 (6 * k + (4 * k + k * k)))
                      (cong (22 +_)
                        (trans (sym (+-assoc 3 (6 * k) (4 * k + k * k)))
                          (trans (cong (_+ (4 * k + k * k)) (+-comm 3 (6 * k)))
                            (+-assoc (6 * k) 3 (4 * k + k * k))))))))))))

    expand-rhs : 4 + 6 * suc (suc (suc k)) ≡ (22 + 6 * k) + 0
    expand-rhs = trans rhs-simp (sym (+-zero-r (22 + 6 * k)))

    absurd : suc (2 + (4 * k + k * k)) ≡ 0 → ⊥
    absurd ()

local-tomography-classification : ∀ β → LocalTomography2 β → (β ≡ 0) ⊎ (β ≡ 2)
local-tomography-classification zero    _  = inl refl
local-tomography-classification (suc zero) eq = ⊥-elim (tomography-real-fails eq)
local-tomography-classification (suc (suc zero)) _ = inr refl
local-tomography-classification (suc (suc (suc k))) eq = ⊥-elim (tomography-ge3-impossible k eq)
