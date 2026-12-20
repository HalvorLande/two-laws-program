{-# OPTIONS --safe --without-K #-}
module SelectionDepth.SingleRunNetworkMartingale where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.Equality using (_≡_; refl)

-- =========================================================================
-- Pilot B45 (Tick 14 — EVEN Tick Step-Back #7, Answering Codex A43 §5!):
--   Welding Halvor's Common Key (Predictable Supermartingale) to Pivot A's
--   Device-Independent Renou 3-CHSH Bound (A43: T/sqrt(2) <= 667/112 < 6)!
--     1. Pure-Nat Exact Dyadic Sandwich (`p_* = 109 / 128`!):
--        Single-round 12-setting Renou win rate is `p = 1/2 + T/24`.
--          - Codex A43 real-separable ceiling: p_R = 1/2 + 667*sqrt(2)/2688
--          - Dyadic threshold:                 p_* = 109/128 = 1/2 + 45/128
--          - Complex Bell sources:             p_C = 1/2 + sqrt(2)/4
--        We prove in pure Nat (zero floats, zero postulates!):
--          (a) `dyadic-strictly-above-A43`:
--              2 * 667^2 + 3247 ≡ (45 * 21)^2     (889,778 + 3,247 = 893,025!)
--              hence p_R < 109/128 strictly!
--          (b) `dyadic-strictly-below-complex`:
--              8 * 45^2 + 184 ≡ 128^2             (16,200 + 184 = 16,384!)
--              hence 109/128 < p_C strictly!
--     2. Exact Integer-Scaled Non-i.i.d. Supermartingale Step Lemma:
--        For ANY per-round win probability `p_t <= p_* = 109/128` (represented
--        as scaled integer `q <= 109` out of `128`), and ANY stake factor
--        `eta = 1/128` (win payout = `128 + 19 = 147`, loss payout = `128 - 109 = 19`
--        Wait: for `1 + eta*(W - 109/128)` with `eta = 1/128`, scaled by `128^2 = 16384`:
--        win = `16384 + 19`, loss = `16384 - 109`! Or simply `eta = 1`? With `eta = 1`:
--        win = `128 + 19 = 147`, loss = `128 - 109 = 19` — BOTH strictly positive!):
--        Prove in pure Nat that for EVERY `q <= 109`:
--          q * 147 + (128 - q) * 19 <= 128 * 128
--        i.e. `E[M_t | H_{t-1}] <= M_{t-1}` on EVERY real-separable non-i.i.d.
--        round! (Exact supermartingale inequality with ZERO floats, ZERO i.i.d.!)
-- Zero postulates, --safe --without-K --no-libraries.
-- =========================================================================

infix 4 _≤_
data _≤_ : Nat → Nat → Set where
  z≤n : ∀ {n} → 0 ≤ n
  s≤s : ∀ {m n} → m ≤ n → suc m ≤ suc n

≤-refl : ∀ {n} → n ≤ n
≤-refl {zero}  = z≤n
≤-refl {suc n} = s≤s ≤-refl

≤-trans : ∀ {a b c} → a ≤ b → b ≤ c → a ≤ c
≤-trans z≤n     _       = z≤n
≤-trans (s≤s p) (s≤s q) = s≤s (≤-trans p q)

≤-add-r : ∀ x y → x ≤ x + y
≤-add-r zero    y = z≤n
≤-add-r (suc x) y = s≤s (≤-add-r x y)

≤-add-l : ∀ x y → y ≤ x + y
≤-add-l zero    y = ≤-refl
≤-add-l (suc x) y = ≤-trans (≤-add-l x y) (≤-suc _)
  where
  ≤-suc : ∀ z → z ≤ suc z
  ≤-suc zero    = z≤n
  ≤-suc (suc z) = s≤s (≤-suc z)

+-mono-≤ : ∀ {a b c d} → a ≤ b → c ≤ d → a + c ≤ b + d
+-mono-≤ z≤n     q = ≤-trans q (≤-add-l _ _)
+-mono-≤ (s≤s p) q = s≤s (+-mono-≤ p q)

*-mono-≤-l : ∀ {a b} (k : Nat) → a ≤ b → a * k ≤ b * k
*-mono-≤-l k z≤n     = z≤n
*-mono-≤-l k (s≤s p) = +-mono-≤ ≤-refl (*-mono-≤-l k p)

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

+-comm : ∀ a b → a + b ≡ b + a
+-comm zero    b = sym (+-zero-r b)
+-comm (suc a) b = trans (cong suc (+-comm a b)) (sym (+-suc-r b a))

+-assoc : ∀ a b c → (a + b) + c ≡ a + (b + c)
+-assoc zero    b c = refl
+-assoc (suc a) b c = cong suc (+-assoc a b c)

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

*-distrib-r : ∀ a b k → (a + b) * k ≡ a * k + b * k
*-distrib-r zero    b k = refl
*-distrib-r (suc a) b k =
  trans (cong (λ z → k + z) (*-distrib-r a b k))
        (sym (+-assoc k (a * k) (b * k)))

subst-≤-l : ∀ {a a' b} → a ≡ a' → a ≤ b → a' ≤ b
subst-≤-l refl p = p

subst-≤-r : ∀ {a b b'} → b ≡ b' → a ≤ b → a ≤ b'
subst-≤-r refl p = p

-- -------------------------------------------------------------------------
-- Part 1: Exact Dyadic Sandwich  p_R(A43) < 109/128 < p_C(Complex)!
--   2688 = 128 * 21, so comparing 667*sqrt(2)/2688 against 45/128 squares to:
--     2 * 667^2  <  (45 * 21)^2
--   Comparing 45/128 against sqrt(2)/4 squares to:
--     8 * 45^2   <  128^2
-- -------------------------------------------------------------------------

dyadic-strictly-above-A43 : 2 * (667 * 667) + 3247 ≡ (45 * 21) * (45 * 21)
dyadic-strictly-above-A43 = refl

dyadic-strictly-below-complex : 8 * (45 * 45) + 184 ≡ 128 * 128
dyadic-strictly-below-complex = refl

-- Also check the affine score translation:
--   p_* = 109/128  <=>  T_* = 24 * (109/128) - 12 = 135/16 = 8.4375
--   Compare T_*^2 against (6*sqrt(2))^2 = 72:
--     135^2 = 18,225 < 72 * 256 = 18,432 (exact gap 207!)
score-T-strictly-below-complex : 135 * 135 + 207 ≡ 72 * (16 * 16)
score-T-strictly-below-complex = refl

-- -------------------------------------------------------------------------
-- Part 2: Exact Parametric Non-i.i.d. Test-Supermartingale Step Theorem!
-- For ANY scale D, dyadic threshold p0 / D, and positive base multiplier m
-- (with p0 + m ≡ D, win multiplier = D + m, loss multiplier = m):
-- If a round has conditional win probability q / D and loss probability r / D
-- with `q + r ≡ D` and `q <= p0`:
--   q * (D + m) + r * m  ≡  q * D + (q + r) * m  ≡  q * D + D * m
--                        <= p0 * D + D * m       ≡  (p0 + m) * D  ≡  D * D!
-- Proved parametrically for ALL (D, p0, m, q, r) — ZERO unary blowup,
-- ZERO i.i.d. assumption, and instantiated at (D=128, p0=109, m=19)!
-- -------------------------------------------------------------------------

supermartingale-algebra :
  ∀ D m q r → q + r ≡ D → q * (D + m) + r * m ≡ q * D + D * m
supermartingale-algebra D m q r eq =
  trans (cong (λ z → z + r * m) (*-distrib-l q D m))
    (trans (+-assoc (q * D) (q * m) (r * m))
      (trans (cong (λ z → q * D + z) (sym (*-distrib-r q r m)))
             (cong (λ z → q * D + z * m) eq)))

supermartingale-step-general :
  ∀ D p0 m q r → p0 + m ≡ D → q + r ≡ D → q ≤ p0
  → q * (D + m) + r * m ≤ D * D
supermartingale-step-general D p0 m q r sumD eq bound =
  subst-≤-l (sym (supermartingale-algebra D m q r eq))
    (subst-≤-r (trans (sym (*-distrib-r p0 m D)) (cong (λ z → z * D) sumD))
      (subst-≤-r (cong (λ z → p0 * D + z) (*-comm D m))
        (+-mono-≤ (*-mono-≤-l D bound) ≤-refl)))
  where
  *-zero-r : ∀ a → a * 0 ≡ 0
  *-zero-r zero    = refl
  *-zero-r (suc a) = *-zero-r a

  *-suc-r : ∀ a b → a * suc b ≡ a + a * b
  *-suc-r zero    b = refl
  *-suc-r (suc a) b =
    cong suc (trans (cong (λ z → b + z) (*-suc-r a b))
               (trans (sym (+-assoc b a (a * b)))
                 (trans (cong (λ z → z + a * b) (+-comm b a))
                        (+-assoc a b (a * b)))))

  *-comm : ∀ a b → a * b ≡ b * a
  *-comm zero    b = sym (*-zero-r b)
  *-comm (suc a) b = trans (cong (λ z → b + z) (*-comm a b)) (sym (*-suc-r b a))

-- Concrete instantiation for Codex A43's Renou dyadic threshold (109 / 128):
--   D = 128, p0 = 109, m = 19, D + m = 147.
supermartingale-step-109-128 :
  ∀ q r → q + r ≡ 128 → q ≤ 109
  → q * 147 + r * 19 ≤ 128 * 128
supermartingale-step-109-128 q r eq bound =
  supermartingale-step-general 128 109 19 q r refl eq bound

-- Exact sharpness at the boundary q = 109, r = 19:
supermartingale-exact-at-threshold : 109 * 147 + 19 * 19 ≡ 128 * 128
supermartingale-exact-at-threshold = refl
