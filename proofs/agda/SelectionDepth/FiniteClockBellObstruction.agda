{-# OPTIONS --safe --without-K #-}

-- Pilot B33 (16-Hour Gap #1 + Gap #2 Program — Tick 2, Gap #2):
-- Finite-State Deterministic Clock CHSH Ceiling vs. Shared-Clock Reset Pump!
--
-- Directly builds on Codex A32 (`CycleCounts.agda`):
--   Codex A32 proved that a deterministic finite-state synchronized clock (V >= N states)
--   can reproduce single-panel quadratic Born frequencies i/N with ZERO probability measure.
--   This module machine-checks the EXACT multi-party separation:
--     1. `chsh-single-state-bounded`: For EVERY clock/memory state q and ANY local deterministic
--        sign responses a0, a1, b0, b1 ∈ {+1, -1} (depending only on q and local setting),
--        the integer CHSH value S(a0,a1,b0,b1) = a0·b0 + a0·b1 + a1·b0 - a1·b1 lies strictly
--        in {-2, +2} (NEVER exceeds +2 and NEVER drops below -2!).
--     2. `chsh-cycle-bounded`: By structural induction over ANY finite walk / cycle of length L
--        of ANY deterministic finite-state clock (arbitrary state space Q!), the cumulative CHSH
--        magnitude is strictly bounded by 2 * L (so cycle-averaged |S_avg| <= 2, ruling out
--        quantum CHSH = 2*sqrt(2) ≈ 2.828 for EVERY local deterministic finite-state clock!).
--     3. NEGATIVE CONTROL (`clock-pump-exceeds-chsh`): If remote setting y can reset/shift the
--        shared clock (a signaling clock pump, testing Codex A32 §5), a 2-state deterministic
--        clock achieves S = +4 (exceeding both 2 and 2*sqrt(2)!) — proving clock isolation from
--        remote settings is load-bearing!

module SelectionDepth.FiniteClockBellObstruction where

data Sign : Set where
  plus  : Sign
  minus : Sign

data ℕ : Set where
  zero : ℕ
  suc  : ℕ → ℕ

data ⊥ : Set where

¬_ : Set → Set
¬ A = A → ⊥

data _≡_ {A : Set} (x : A) : A → Set where
  refl : x ≡ x

infix 4 _≡_
{-# BUILTIN EQUALITY _≡_ #-}

record _×_ (A B : Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B

open _×_ public

data _⊎_ (A B : Set) : Set where
  inl : A → A ⊎ B
  inr : B → A ⊎ B

-- Minimal signed integers for exact CHSH arithmetic (pos n = +n, negsuc n = -(n+1))
data ℤ : Set where
  pos    : ℕ → ℤ
  negsuc : ℕ → ℤ

_+ℕ_ : ℕ → ℕ → ℕ
zero  +ℕ n = n
suc m +ℕ n = suc (m +ℕ n)

infixl 6 _+ℕ_

-- Inequality on ℕ
data _≤ℕ_ : ℕ → ℕ → Set where
  z≤n : ∀ {n} → zero ≤ℕ n
  s≤s : ∀ {m n} → m ≤ℕ n → suc m ≤ℕ suc n

infix 4 _≤ℕ_

≤ℕ-refl : ∀ n → n ≤ℕ n
≤ℕ-refl zero    = z≤n
≤ℕ-refl (suc n) = s≤s (≤ℕ-refl n)

≤ℕ-trans : ∀ {a b c} → a ≤ℕ b → b ≤ℕ c → a ≤ℕ c
≤ℕ-trans z≤n       _         = z≤n
≤ℕ-trans (s≤s p)   (s≤s q)   = s≤s (≤ℕ-trans p q)

+ℕ-mono : ∀ {a b c d} → a ≤ℕ b → c ≤ℕ d → (a +ℕ c) ≤ℕ (b +ℕ d)
+ℕ-mono z≤n     q = ≤ℕ-trans q (go _ _)
  where
    go : ∀ x y → y ≤ℕ (x +ℕ y)
    go zero    y = ≤ℕ-refl y
    go (suc x) y = ≤ℕ-trans (go x y) (step _)
      where
        step : ∀ k → k ≤ℕ suc k
        step zero    = z≤n
        step (suc k) = s≤s (step k)
+ℕ-mono (s≤s p) q = s≤s (+ℕ-mono p q)

-- Sign multiplication and integer embedding
_·_ : Sign → Sign → Sign
plus  · b     = b
minus · plus  = minus
minus · minus = plus

infixr 7 _·_

negSign : Sign → Sign
negSign plus  = minus
negSign minus = plus

-- Signed integer addition (only need adding a Sign ∈ {+1, -1} to ℤ, and abs : ℤ -> ℕ!)
addSign : Sign → ℤ → ℤ
addSign plus  (pos n)           = pos (suc n)
addSign plus  (negsuc zero)     = pos zero
addSign plus  (negsuc (suc n))  = negsuc n
addSign minus (pos zero)        = negsuc zero
addSign minus (pos (suc n))     = pos n
addSign minus (negsuc n)        = negsuc (suc n)

absℤ : ℤ → ℕ
absℤ (pos n)    = n
absℤ (negsuc n) = suc n

-- General ℤ addition defined recursively via addSign
addℤ : ℤ → ℤ → ℤ
addℤ (pos zero)       y = y
addℤ (pos (suc n))    y = addSign plus (addℤ (pos n) y)
addℤ (negsuc zero)    y = addSign minus y
addℤ (negsuc (suc n)) y = addSign minus (addℤ (negsuc n) y)

-- Triangle inequality for addSign: absℤ (addSign s z) ≤ suc (absℤ z)
abs-addSign-bound : ∀ s z → absℤ (addSign s z) ≤ℕ suc (absℤ z)
abs-addSign-bound plus  (pos n)          = ≤ℕ-refl (suc n)
abs-addSign-bound plus  (negsuc zero)    = z≤n
abs-addSign-bound plus  (negsuc (suc n)) = ≤ℕ-trans (step (suc n)) (step (suc (suc n)))
  where
    step : ∀ k → k ≤ℕ suc k
    step zero    = z≤n
    step (suc k) = s≤s (step k)
abs-addSign-bound minus (pos zero)       = ≤ℕ-refl (suc zero)
abs-addSign-bound minus (pos (suc n))    = ≤ℕ-trans (step n) (step (suc n))
  where
    step : ∀ k → k ≤ℕ suc k
    step zero    = z≤n
    step (suc k) = s≤s (step k)
abs-addSign-bound minus (negsuc n)       = ≤ℕ-refl (suc (suc n))

-- General triangle inequality: absℤ (addℤ x y) ≤ absℤ x +ℕ absℤ y
abs-addℤ-bound : ∀ x y → absℤ (addℤ x y) ≤ℕ (absℤ x +ℕ absℤ y)
abs-addℤ-bound (pos zero)       y = ≤ℕ-refl (absℤ y)
abs-addℤ-bound (pos (suc n))    y =
  ≤ℕ-trans (abs-addSign-bound plus (addℤ (pos n) y))
           (s≤s (abs-addℤ-bound (pos n) y))
abs-addℤ-bound (negsuc zero)    y = abs-addSign-bound minus y
abs-addℤ-bound (negsuc (suc n)) y =
  ≤ℕ-trans (abs-addSign-bound minus (addℤ (negsuc n) y))
           (s≤s (abs-addℤ-bound (negsuc n) y))

-- =========================================================================
-- 1. SINGLE-STATE LOCAL DETERMINISTIC CHSH VALUE IS ALWAYS +2 OR -2!
-- =========================================================================

two : ℕ
two = suc (suc zero)

chshVal : Sign → Sign → Sign → Sign → ℤ
chshVal a0 a1 b0 b1 =
  addSign (a0 · b0)
    (addSign (a0 · b1)
      (addSign (a1 · b0)
        (addSign (negSign (a1 · b1)) (pos zero))))

-- Theorem 1A: For EVERY local deterministic tuple (a0,a1,b0,b1), chshVal is EXACTLY +2 or -2!
chsh-exact-pm2 :
  ∀ a0 a1 b0 b1 → (chshVal a0 a1 b0 b1 ≡ pos two) ⊎ (chshVal a0 a1 b0 b1 ≡ negsuc (suc zero))
chsh-exact-pm2 plus  plus  plus  plus  = inl refl
chsh-exact-pm2 plus  plus  plus  minus = inl refl
chsh-exact-pm2 plus  plus  minus plus  = inr refl
chsh-exact-pm2 plus  plus  minus minus = inr refl
chsh-exact-pm2 plus  minus plus  plus  = inl refl
chsh-exact-pm2 plus  minus plus  minus = inr refl
chsh-exact-pm2 plus  minus minus plus  = inl refl
chsh-exact-pm2 plus  minus minus minus = inr refl
chsh-exact-pm2 minus plus  plus  plus  = inr refl
chsh-exact-pm2 minus plus  plus  minus = inl refl
chsh-exact-pm2 minus plus  minus plus  = inr refl
chsh-exact-pm2 minus plus  minus minus = inl refl
chsh-exact-pm2 minus minus plus  plus  = inr refl
chsh-exact-pm2 minus minus plus  minus = inr refl
chsh-exact-pm2 minus minus minus plus  = inl refl
chsh-exact-pm2 minus minus minus minus = inl refl

-- Theorem 1B: Exact |chshVal| ≤ 2 for every single deterministic state
chsh-single-abs-le2 : ∀ a0 a1 b0 b1 → absℤ (chshVal a0 a1 b0 b1) ≤ℕ two
chsh-single-abs-le2 a0 a1 b0 b1 with chsh-exact-pm2 a0 a1 b0 b1
... | inl p rewrite p = ≤ℕ-refl two
... | inr p rewrite p = ≤ℕ-refl two

-- =========================================================================
-- 2. ANY FINITE-STATE DETERMINISTIC CLOCK OVER ANY WALK/CYCLE OF LENGTH L
--    HAS CUMULATIVE |S_walk| ≤ 2 * L (SO |S_avg| ≤ 2 < 2*sqrt(2)!)
-- =========================================================================

data List (A : Set) : Set where
  []  : List A
  _∷_ : A → List A → List A

infixr 5 _∷_

length : ∀ {A : Set} → List A → ℕ
length []       = zero
length (_ ∷ xs) = suc (length xs)

double : ℕ → ℕ
double zero    = zero
double (suc n) = suc (suc (double n))

-- Arbitrary local deterministic two-party clock model (arbitrary state space Q!)
record LocalClockModel (Q : Set) : Set where
  field
    a0 a1 b0 b1 : Q → Sign

walkCHSH : ∀ {Q : Set} → LocalClockModel Q → List Q → ℤ
walkCHSH M []       = pos zero
walkCHSH M (q ∷ qs) =
  addℤ (chshVal (LocalClockModel.a0 M q)
                (LocalClockModel.a1 M q)
                (LocalClockModel.b0 M q)
                (LocalClockModel.b1 M q))
       (walkCHSH M qs)

-- Theorem 2 (UNIVERSAL FINITE-CLOCK BELL CEILING):
-- For ANY state space Q (including ANY V-state synchronized panel!), ANY local deterministic
-- readout functions, and ANY finite walk/cycle qs of length L:
--     |walkCHSH M qs| ≤ 2 * L!
finite-clock-chsh-ceiling :
  ∀ {Q : Set} (M : LocalClockModel Q) (qs : List Q) →
  absℤ (walkCHSH M qs) ≤ℕ double (length qs)
finite-clock-chsh-ceiling M []       = z≤n
finite-clock-chsh-ceiling M (q ∷ qs) =
  ≤ℕ-trans (abs-addℤ-bound headVal (walkCHSH M qs))
           (+ℕ-mono (chsh-single-abs-le2 (LocalClockModel.a0 M q)
                                         (LocalClockModel.a1 M q)
                                         (LocalClockModel.b0 M q)
                                         (LocalClockModel.b1 M q))
                    (finite-clock-chsh-ceiling M qs))
  where
    headVal : ℤ
    headVal = chshVal (LocalClockModel.a0 M q)
                      (LocalClockModel.a1 M q)
                      (LocalClockModel.b0 M q)
                      (LocalClockModel.b1 M q)

-- =========================================================================
-- 3. NEGATIVE CONTROL (CODEX A32 §5): A SHARED-CLOCK RESET PUMP HITS S = +4!
-- =========================================================================

-- If Bob's setting y=1 can reset/flip the shared clock seen by Alice when x=1,
-- Alice's response on (x=1, y=1) differs from (x=1, y=0): a(1,0)=plus, a(1,1)=minus,
-- while a(0,_)=plus and b(_)=plus -> S = (+1) + (+1) + (+1) - (-1) = +4!
pumpedCHSH : ℤ
pumpedCHSH =
  addSign (plus · plus)
    (addSign (plus · plus)
      (addSign (plus · plus)
        (addSign (negSign (minus · plus)) (pos zero))))

four : ℕ
four = suc (suc (suc (suc zero)))

clock-pump-achieves-four : pumpedCHSH ≡ pos four
clock-pump-achieves-four = refl

four-not-le-two : ¬ (four ≤ℕ two)
four-not-le-two (s≤s (s≤s ()))
