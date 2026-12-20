{-# OPTIONS --safe --without-K #-}
module SelectionDepth.MatchedProbeAndCovarianceDefect where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.Equality using (_≡_; refl)

-- =========================================================================
-- Pilot B48 (Tick 17 — Independent Cross-Check of Codex A46 + Within-Round
-- Covariance-Defect Tolerance Theorem for Matched Reference Probes!):
--   1. Exact Pure-Nat Cross-Checks of A46's Joint Margins & Cash Reserve:
--      (a) Four-branch reserve slack (`a46-reserve-slack`):
--          152 + 872 ≡ 1024  =>  152 * 2^(-19) < 1/512 = 1024 * 2^(-19)
--          with exact reserve slack 872 * 2^(-19)!
--      (b) Signed joint-state bound (`1024 * q_game <= 869 + 8 * tau`):
--          - tau = +1: r + b = 1/2 + 127*sqrt(2)/504 < 877/1024 = 1/2 + 365/1024
--            2 * 32512^2 + 1019812 ≡ 45990^2
--          - tau = -1: r - b = 1/2 + 121*sqrt(2)/504 < 861/1024 = 1/2 + 349/1024
--            2 * 30976^2 + 14687524 ≡ 43974^2
--      (c) Matched-probe constants (`1024*(r + b/4) < 871`, `1024*b < 9`):
--          - 2 * 15968^2 + 1574641 ≡ 22617^2
--          - 2 * 128^2 + 2953 ≡ 189^2
--   2. Parametric Bounded Within-Round Covariance-Defect Theorem (A47 Preview):
--      If two probe calls to the same chosen map suffer a bounded negative
--      within-round covariance defect `c_cov` (scaled natural `Cov`), so that
--      `Ksq <= L * (Z_a + Cov)` instead of `Ksq <= L * Z_a`:
--      Prove parametrically in pure Nat that adding `9 * L * Cov` to the game
--      threshold restores the exact nonpositive supermartingale drift bound:
--        if   Q_g <= B_0 + 9 * Ksq   and   Ksq <= L * (Z_a + Cov)
--        then Q_g <= (B_0 + 9 * L * Cov) + 9 * L * Z_a!
--   3. Concrete 5% Leakage + 10% Covariance-Defect Certificate (`L = 1` rebit):
--      871 + 9*(5/100) + 9*(10/100) = 872.35 < 873, and 873/1024 < p_C:
--        361^2 + 751 ≡ 2 * 256^2!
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

*-mono-≤-r : ∀ (k : Nat) {a b} → a ≤ b → k * a ≤ k * b
*-mono-≤-r zero    _ = z≤n
*-mono-≤-r (suc k) p = +-mono-≤ p (*-mono-≤-r k p)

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

subst-≤-r : ∀ {a b b'} → b ≡ b' → a ≤ b → a ≤ b'
subst-≤-r refl p = p

-- -------------------------------------------------------------------------
-- Part 1: Exact Pure-Nat Cross-Checks of A46 Reserve & Joint Margins
-- -------------------------------------------------------------------------

a46-reserve-slack : 152 + 872 ≡ 1024
a46-reserve-slack = refl

a46-signed-tau-plus-below-877-1024 : 2 * (32512 * 32512) + 1019812 ≡ 45990 * 45990
a46-signed-tau-plus-below-877-1024 = refl

a46-signed-tau-minus-below-861-1024 : 2 * (30976 * 30976) + 14687524 ≡ 43974 * 43974
a46-signed-tau-minus-below-861-1024 = refl

a46-matched-base-below-871-1024 : 2 * (15968 * 15968) + 1574641 ≡ 22617 * 22617
a46-matched-base-below-871-1024 = refl

a46-matched-slope-below-9 : 2 * (128 * 128) + 2953 ≡ 189 * 189
a46-matched-slope-below-9 = refl

-- -------------------------------------------------------------------------
-- Part 2: Parametric Bounded Within-Round Covariance-Defect Theorem!
--   If  Q_g <= B_0 + 9 * Ksq   and   Ksq <= L * (Z_a + Cov)
--   then  Q_g <= (B_0 + 9 * (L * Cov)) + 9 * (L * Z_a)!
-- -------------------------------------------------------------------------

rearrange-cov :
  ∀ B0 L Za Cov → B0 + 9 * (L * (Za + Cov)) ≡ (B0 + 9 * (L * Cov)) + 9 * (L * Za)
rearrange-cov B0 L Za Cov =
  trans (cong (λ z → B0 + 9 * z) (*-distrib-l L Za Cov))
    (trans (cong (λ z → B0 + z) (*-distrib-l 9 (L * Za) (L * Cov)))
      (trans (cong (λ z → B0 + z) (+-comm (9 * (L * Za)) (9 * (L * Cov))))
             (sym (+-assoc B0 (9 * (L * Cov)) (9 * (L * Za))))))

covariance-defect-preserves-supermartingale :
  ∀ Qg B0 Ksq L Za Cov
  → Qg ≤ B0 + 9 * Ksq
  → Ksq ≤ L * (Za + Cov)
  → Qg ≤ (B0 + 9 * (L * Cov)) + 9 * (L * Za)
covariance-defect-preserves-supermartingale Qg B0 Ksq L Za Cov h1 h2 =
  subst-≤-r (rearrange-cov B0 L Za Cov)
    (≤-trans h1 (+-mono-≤ (≤-refl {B0}) (*-mono-≤-r 9 h2)))

-- -------------------------------------------------------------------------
-- Part 3: Concrete Rebit (L=1) 5% Leakage + 10% Covariance-Defect Margin!
--   871*100 + 9*5 + 9*10 = 87,235 <= 87,300 = 873*100 (slack 65)
--   and 873/1024 = 1/2 + 361/1024 < 1/2 + sqrt(2)/4 (361^2 + 751 = 2*256^2)
-- -------------------------------------------------------------------------

rebit-5pct-leak-10pct-cov-below-873 : 871 * 100 + 9 * 5 + 9 * 10 + 65 ≡ 873 * 100
rebit-5pct-leak-10pct-cov-below-873 = refl

rebit-873-1024-strictly-below-complex : 361 * 361 + 751 ≡ 2 * (256 * 256)
rebit-873-1024-strictly-below-complex = refl
