{-# OPTIONS --safe --without-K #-}
module SelectionDepth.VectorSkewInversion where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.Equality using (_≡_; refl)

-- =========================================================================
-- Pilot B47 (Tick 16 — EVEN Tick Step-Back #8 & 67/67 Master Replay):
--   Independent Cross-Check of Codex A45's Non-Product Vector Skew-Inversion
--   Bound (2 <= 21*d + 3*nu), Combined Reset+Leakage Margin (kappa <= 1/10 +
--   1% contamination < 109/128), and Fixed-Channel Skew-Parameter Count!
--     1. Parametric Non-Product Skew Elimination (`a45-skew-elimination`):
--        For ALL scaled naturals M, D, W, Nu:
--          if   3*M <= 9*D + 3*W + 3*Nu   and   3*W <= M + 12*D
--          then 2*M <= 21*D + 3*Nu!
--        (NO product decomposition required — extends A44 to arbitrary real
--        states with skew-contraction ceiling nu!)
--     2. Exact Kappa = 1/10 Deficit Derivation (`a45-kappa-tenth-deficit`):
--        Setting M = 10*S and Nu = S (so nu = 1/10):
--          if   20*S <= 21*D + 3*S   then   17*S <= 21*D!
--        (i.e. d >= 17/210, hence T/sqrt(2) <= 1243/210!)
--     3. Exact Pure-Nat Combined Margin Certificate (kappa <= 1/10 + 1% leak):
--        (a) p_good = 1/2 + 1243*sqrt(2)/5040 < 849/1000:
--              1243*sqrt(2)/5040 < 349/1000
--              <=> 2 * (1243 * 125)^2 < (349 * 630)^2
--              (1243*125 = 155,375; 349*630 = 219,870;
--               2 * 155375^2 = 48,282,781,250 < 48,342,816,900 = 219870^2,
--               exact slack = 60,035,650!)
--        (b) With 1% arbitrary contamination (99% good <= 849/1000, 1% <= 1):
--              (99 * 849 + 1000) / 100000 = 85051 / 100000 < 109 / 128:
--              128 * 85051 + 13472 ≡ 109 * 100000!
--     4. Exact Skew-Block Parameter Count (`C(r,2) * C(m,2)`):
--        Checks concrete reference-test lower bounds for (r,m) = (2,2)->1,
--        (3,2)->3, (4,2)->6, (4,4)->36!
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

+-cancel-l-≤ : ∀ k {a b} → k + a ≤ k + b → a ≤ b
+-cancel-l-≤ zero    p       = p
+-cancel-l-≤ (suc k) (s≤s p) = +-cancel-l-≤ k p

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

subst-≤-l : ∀ {a a' b} → a ≡ a' → a ≤ b → a' ≤ b
subst-≤-l refl p = p

subst-≤-r : ∀ {a b b'} → b ≡ b' → a ≤ b → a ≤ b'
subst-≤-r refl p = p

distrib-r : ∀ a b x → a * x + b * x ≡ (a + b) * x
distrib-r zero    b x = refl
distrib-r (suc a) b x =
  trans (+-assoc x (a * x) (b * x)) (cong (λ z → x + z) (distrib-r a b x))

-- -------------------------------------------------------------------------
-- Part 1: Parametric Non-Product Skew Elimination (A45 §4: 2*M <= 21*D + 3*Nu)
-- -------------------------------------------------------------------------

rearrange-skew : ∀ M D Nu → (9 * D + (M + 12 * D)) + 3 * Nu ≡ M + (21 * D + 3 * Nu)
rearrange-skew M D Nu =
  trans (cong (λ z → z + 3 * Nu) inner)
        (+-assoc M (21 * D) (3 * Nu))
  where
  inner : 9 * D + (M + 12 * D) ≡ M + 21 * D
  inner =
    trans (sym (+-assoc (9 * D) M (12 * D)))
      (trans (cong (λ z → z + 12 * D) (+-comm (9 * D) M))
        (trans (+-assoc M (9 * D) (12 * D))
               (cong (λ z → M + z) (distrib-r 9 12 D))))

a45-skew-elimination :
  ∀ M D W Nu → 3 * M ≤ (9 * D + 3 * W) + 3 * Nu → 3 * W ≤ M + 12 * D
  → 2 * M ≤ 21 * D + 3 * Nu
a45-skew-elimination M D W Nu h1 h2 =
  +-cancel-l-≤ M
    (subst-≤-r (rearrange-skew M D Nu)
      (≤-trans h1 (+-mono-≤ (+-mono-≤ (≤-refl {9 * D}) h2) (≤-refl {3 * Nu}))))

-- -------------------------------------------------------------------------
-- Part 2: Exact kappa = 1/10 Deficit (20*S <= 21*D + 3*S  =>  17*S <= 21*D)
-- -------------------------------------------------------------------------

a45-kappa-tenth-deficit :
  ∀ S D → 20 * S ≤ 21 * D + 3 * S → 17 * S ≤ 21 * D
a45-kappa-tenth-deficit S D h =
  +-cancel-l-≤ (3 * S)
    (subst-≤-l (sym (distrib-r 3 17 S))
      (subst-≤-r (+-comm (21 * D) (3 * S)) h))

-- -------------------------------------------------------------------------
-- Part 3: Exact Combined Margin Certificates (kappa <= 0.1 + 1% leak < 109/128)
-- -------------------------------------------------------------------------

-- p_good = 1/2 + 1243*sqrt(2)/5040 < 849/1000:
a45-kappa01-good-below-849-1000 :
  2 * (155375 * 155375) + 60035650 ≡ 219870 * 219870
a45-kappa01-good-below-849-1000 = refl

-- 99% * (849/1000) + 1% * 1 = 85051/100000 < 109/128 (exact slack 13472 / 12800000):
a45-kappa01-plus-1pct-below-109-128 :
  128 * (99 * 849 + 1000) + 13472 ≡ 109 * 100000
a45-kappa01-plus-1pct-below-109-128 = refl

-- -------------------------------------------------------------------------
-- Part 4: Exact Fixed-Channel Skew-Block Parameter Count C(r,2)*C(m,2)
-- -------------------------------------------------------------------------

skewCount : Nat → Nat
skewCount zero          = 0
skewCount (suc zero)    = 0
skewCount (suc (suc k)) = suc k + skewCount (suc k)

skew-params-2x2 : skewCount 2 * skewCount 2 ≡ 1
skew-params-2x2 = refl

skew-params-3x2 : skewCount 3 * skewCount 2 ≡ 3
skew-params-3x2 = refl

skew-params-4x2 : skewCount 4 * skewCount 2 ≡ 6
skew-params-4x2 = refl

skew-params-4x4 : skewCount 4 * skewCount 4 ≡ 36
skew-params-4x4 = refl
