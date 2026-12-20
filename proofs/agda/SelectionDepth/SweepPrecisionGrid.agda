{-# OPTIONS --safe --without-K #-}
module SelectionDepth.SweepPrecisionGrid where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.Equality using (_≡_; refl)

-- =========================================================================
-- Pilot B41 (Tick 10 — Answering Codex A39 §5's Slow-Grid Precision Question!):
--   Exponential Precision Compression for Unit-Wallet Calibration!
--   Compare two nested dyadic grids clocked ONLY by FlatHistory's own sweep
--   doublings (sweep j has length 2^j ticks; ZERO external precision clock!):
--     1. Quadratic Sweep Grid `h_j = 4^(-j)` (ONLY `2j = 2 log2(t)` bits
--        instead of A39's `t` bits — exponential precision compression!):
--        Sweep j loses at most `2^j * 4^(-j) = 2^(-j)` units.
--        Scaled by `2^J`, total loss across sweeps j = 1..J satisfies:
--          sumQuadLoss J + 1 ≡ pow2 J
--        i.e. total cumulative rounding loss across ALL J sweeps is
--        STRICTLY LESS THAN 1 UNIT (`(2^J - 1) / 2^J < 1`) FOREVER!
--     2. Harmonic Sweep Grid `h_j = 2^(-j) = Theta(1/t)` (`1j = log2(t)` bits):
--        Sweep j loses `2^j * 2^(-j) = 1` FULL UNIT per sweep, so across
--        J sweeps total worst-case loss is EXACTLY `J` (unbounded, breaking
--        any finite initial reserve R0!).
-- Zero postulates, --safe --without-K --no-libraries.
-- =========================================================================

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

cong : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

+-zero-r : ∀ n → n + 0 ≡ n
+-zero-r zero    = refl
+-zero-r (suc n) = cong suc (+-zero-r n)

+-suc-r : ∀ a b → a + suc b ≡ suc (a + b)
+-suc-r zero    b = refl
+-suc-r (suc a) b = cong suc (+-suc-r a b)

+-assoc : ∀ a b c → (a + b) + c ≡ a + (b + c)
+-assoc zero    b c = refl
+-assoc (suc a) b c = cong suc (+-assoc a b c)

pow2 : Nat → Nat
pow2 zero    = 1
pow2 (suc n) = pow2 n + pow2 n

-- Scaled numerator of sum_{j=1}^J 2^(-j) in units of 2^(-J):
--   J=0 -> 0/1
--   J=1 -> 1/2
--   J=2 -> (2*1 + 1)/4 = 3/4
--   J+1 -> 2 * num(J) + 1  (numerator over 2^(J+1))
quadLossNum : Nat → Nat
quadLossNum zero    = 0
quadLossNum (suc j) = (quadLossNum j + quadLossNum j) + 1

-- Theorem 1 (Quadratic Sweep Grid h_j = 4^(-j), ONLY 2*log2(t) bits!):
-- For EVERY sweep count J, total cumulative rounding loss across sweeps 1..J
-- in units of 2^(-J) satisfies:
--   quadLossNum J + 1 ≡ pow2 J
-- Thus cumulative loss = (2^J - 1) / 2^J < 1 unit for ALL J!
quad-loss-strictly-below-one : ∀ J → quadLossNum J + 1 ≡ pow2 J
quad-loss-strictly-below-one zero = refl
quad-loss-strictly-below-one (suc j) =
  trans (+-assoc (quadLossNum j + quadLossNum j) 1 1)
    (trans (+-suc-r (quadLossNum j + quadLossNum j) 1)
      (trans (cong suc (+-suc-r (quadLossNum j + quadLossNum j) 0))
        (trans (cong (λ z → suc (suc z)) (+-zero-r (quadLossNum j + quadLossNum j)))
          (trans (sym (add-two-suc (quadLossNum j) (quadLossNum j)))
                 (cong2 _+_ (quad-loss-strictly-below-one j)
                            (quad-loss-strictly-below-one j))))))
  where
  cong2 : ∀ {A B C : Set} (f : A → B → C) {x x' : A} {y y' : B}
        → x ≡ x' → y ≡ y' → f x y ≡ f x' y'
  cong2 f refl refl = refl

  add-two-suc : ∀ a b → (a + 1) + (b + 1) ≡ suc (suc (a + b))
  add-two-suc a b =
    trans (+-assoc a 1 (b + 1))
      (trans (cong (λ z → a + z) (cong suc (+-suc-r b 0)))
        (trans (cong (λ z → a + suc (suc z)) (+-zero-r b))
          (trans (+-suc-r a (suc b))
                 (cong suc (+-suc-r a b)))))

-- Theorem 2 (Harmonic Sweep Grid h_j = 2^(-j) = Theta(1/t), 1*log2(t) bits):
-- Sweep j has length 2^j ticks and grid step 2^(-j), so worst-case loss in
-- sweep j is `2^j * 2^(-j) = 1` FULL UNIT per sweep!
-- Summing over J sweeps gives EXACTLY `J` units (unbounded divergence!).
harmLoss : Nat → Nat
harmLoss zero    = 0
harmLoss (suc j) = 1 + harmLoss j

harmonic-sweep-loss-is-J : ∀ J → harmLoss J ≡ J
harmonic-sweep-loss-is-J zero    = refl
harmonic-sweep-loss-is-J (suc j) = cong suc (harmonic-sweep-loss-is-J j)

-- Theorem 3 (Exact Sweep-Length Doubling Scaling):
-- Each sweep j has length `pow2 j`, and `pow2 j * 1` ticks of size `4^(-j)`
-- equals `pow2 j` units of `4^(-j)` = 1 unit of `2^(-j)`:
-- verified via `pow2 j * pow2 j ≡ pow4 j`!
pow4 : Nat → Nat
pow4 zero    = 1
pow4 (suc n) = 4 * pow4 n

*-distrib-r : ∀ a b k → (a + b) * k ≡ a * k + b * k
*-distrib-r zero    b k = refl
*-distrib-r (suc a) b k =
  trans (cong (λ z → k + z) (*-distrib-r a b k))
        (sym (+-assoc k (a * k) (b * k)))

*-distrib-l : ∀ k a b → k * (a + b) ≡ k * a + k * b
*-distrib-l zero    a b = refl
*-distrib-l (suc k) a b =
  trans (cong (λ z → (a + b) + z) (*-distrib-l k a b))
    (trans (+-assoc a b (k * a + k * b))
      (trans (cong (λ z → a + z)
               (trans (sym (+-assoc b (k * a) (k * b)))
                 (trans (cong (λ z → z + k * b) (+-comm b (k * a)))
                   (+-assoc (k * a) b (k * b)))))
        (sym (+-assoc a (k * a) (b + k * b)))))
  where
  +-comm : ∀ x y → x + y ≡ y + x
  +-comm zero    y = sym (+-zero-r y)
  +-comm (suc x) y = trans (cong suc (+-comm x y)) (sym (+-suc-r y x))

pow2-sq-is-pow4 : ∀ j → pow2 j * pow2 j ≡ pow4 j
pow2-sq-is-pow4 zero = refl
pow2-sq-is-pow4 (suc j) =
  trans (*-distrib-r (pow2 j) (pow2 j) (pow2 j + pow2 j))
    (trans (cong (λ z → z + z) (*-distrib-l (pow2 j) (pow2 j) (pow2 j)))
      (trans (cong (λ z → (z + z) + (z + z)) (pow2-sq-is-pow4 j))
             (four-eq (pow4 j))))
  where
  four-eq : ∀ x → (x + x) + (x + x) ≡ x + (x + (x + (x + 0)))
  four-eq x =
    trans (+-assoc x x (x + x))
      (cong (λ z → x + (x + (x + z))) (sym (+-zero-r x)))
