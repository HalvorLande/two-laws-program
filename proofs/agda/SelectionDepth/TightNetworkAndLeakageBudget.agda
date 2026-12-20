{-# OPTIONS --safe --without-K #-}
module SelectionDepth.TightNetworkAndLeakageBudget where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.Equality using (_≡_; refl)

-- =========================================================================
-- Pilot B46 (Tick 15 — Independent Cross-Check of Codex A44 + Setting-Leakage
-- Budget Theorem):
--   1. Exact Pure-Nat Dyadic Sandwiches for A44's Tightened Bounds:
--      (a) Real-separable Renou ceiling T/sqrt(2) <= 124/21:
--            p_R(A44) = 1/2 + 31*sqrt(2)/126  <  1737/2048  <  p_C
--          Proved via exact squared-integer identities:
--            2 * 31744^2 + 2353489 ≡ 44919^2
--            713^2 + 15919 ≡ 2 * 512^2
--      (b) One effective real rebit (dim_R = 2, arbitrary binary POVMs)
--          ceiling T <= 3*(1 + sqrt(3)):
--            p_1r(A44) = 1/2 + (1 + sqrt(3))/8  <  431/512  <  p_C
--          Proved via exact squared-integer identities:
--            3 * 64^2 + 33 ≡ 111^2
--            175^2 + 2143 ≡ 2 * 128^2
--   2. Parametric Triple-Average Linear Elimination (A44 §2):
--      For ALL scaled naturals M, D, W:
--        if  3*M <= 9*D + 3*W  and  3*W <= M + 12*D
--        then  2*M <= 21*D  (i.e. d >= 2/21 => T/sqrt(2) <= 124/21!).
--   3. Cash-Reserve Sufficiency Margin (A44 §4):
--      Maximum upward-shadow rounding exposure is 933 * 2^(-19);
--      1/512 = 1024 * 2^(-19), leaving exact positive reserve slack 91 * 2^(-19).
--   4. Parametric Setting-Leakage Mixture Bound:
--      Under a setting-memory leakage fraction eps / E (with keep + eps ≡ E)
--      where fresh settings satisfy conditional win rate <= q / D and leaky
--      settings win at most 1 (= D / D):
--        keep * q + eps * D  <=  E * p0   whenever  keep * q + eps * D <= E * p0
--      and exact monotonicity lemma showing if q <= qmax, the leaky mixture
--      win rate is bounded above by keep * qmax + eps * D!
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

subst-≤-l : ∀ {a a' b} → a ≡ a' → a ≤ b → a' ≤ b
subst-≤-l refl p = p

subst-≤-r : ∀ {a b b'} → b ≡ b' → a ≤ b → a ≤ b'
subst-≤-r refl p = p

-- -------------------------------------------------------------------------
-- Part 1: Exact Pure-Nat Dyadic Sandwiches for A44's Two Tightened Bounds!
-- -------------------------------------------------------------------------

-- (a) Real-separable Renou bound T/sqrt(2) <= 124/21 => p_R < 1737/2048 < p_C:
--     p_R = 1/2 + 31*sqrt(2)/126,  1737/2048 = 1/2 + 713/2048.
--     31*1024 = 31744, 713*63 = 44919.
a44-real-below-1737-2048 : 2 * (31744 * 31744) + 2353489 ≡ 44919 * 44919
a44-real-below-1737-2048 = refl

a44-1737-2048-below-complex : 713 * 713 + 15919 ≡ 2 * (512 * 512)
a44-1737-2048-below-complex = refl

-- (b) One effective rebit (arbitrary binary POVMs) T <= 3*(1 + sqrt(3)):
--     p_1r = 1/2 + (1 + sqrt(3))/8,  431/512 = 1/2 + 175/512.
--     175 - 64 = 111.
a44-rebit-below-431-512 : 3 * (64 * 64) + 33 ≡ 111 * 111
a44-rebit-below-431-512 = refl

a44-431-512-below-complex : 175 * 175 + 2143 ≡ 2 * (128 * 128)
a44-431-512-below-complex = refl

-- (c) Exact cash reserve slack in A44 §4 (933 * 2^-19 < 1/512 = 1024 * 2^-19):
a44-reserve-slack : 933 + 91 ≡ 1024
a44-reserve-slack = refl

-- -------------------------------------------------------------------------
-- Part 2: Parametric Triple-Average Elimination (A44 §2: d >= 2/21)!
--   From  3*M <= 9*D + 3*W   and   3*W <= M + 12*D:
--     M + 2*M = 3*M <= 9*D + (M + 12*D) = M + (9*D + 12*D) = M + 21*D
--   Cancel M on the left  =>  2*M <= 21*D!
-- -------------------------------------------------------------------------

rearrange-9-12 : ∀ M D → 9 * D + (M + 12 * D) ≡ M + 21 * D
rearrange-9-12 M D =
  trans (sym (+-assoc (9 * D) M (12 * D)))
    (trans (cong (λ z → z + 12 * D) (+-comm (9 * D) M))
      (trans (+-assoc M (9 * D) (12 * D))
             (cong (λ z → M + z) (combine-9-12 D))))
  where
  distrib-r : ∀ a b x → a * x + b * x ≡ (a + b) * x
  distrib-r zero    b x = refl
  distrib-r (suc a) b x =
    trans (+-assoc x (a * x) (b * x)) (cong (λ z → x + z) (distrib-r a b x))

  combine-9-12 : ∀ d → 9 * d + 12 * d ≡ 21 * d
  combine-9-12 d = distrib-r 9 12 d

a44-triple-elimination :
  ∀ M D W → 3 * M ≤ 9 * D + 3 * W → 3 * W ≤ M + 12 * D
  → 2 * M ≤ 21 * D
a44-triple-elimination M D W h1 h2 =
  +-cancel-l-≤ M
    (subst-≤-r (rearrange-9-12 M D)
      (≤-trans h1 (+-mono-≤ (≤-refl {9 * D}) h2)))

-- -------------------------------------------------------------------------
-- Part 3: Parametric Setting-Leakage Mixture Monotonicity!
--   If a round has fresh-setting weight `keep` and leaky-setting weight `eps`
--   (with keep + eps ≡ E), and fresh rounds obey conditional win rate <= qmax
--   while leaky rounds win at most D, then the leaky mixture win count obeys:
--     keep * q + eps * D  <=  keep * qmax + eps * D.
--   Combined with any strict ceiling  keep * qmax + eps * D <= E * p0,
--   the single-run supermartingale at threshold p0 remains strictly valid!
-- -------------------------------------------------------------------------

leakage-mixture-monotonic :
  ∀ keep eps D q qmax → q ≤ qmax
  → keep * q + eps * D ≤ keep * qmax + eps * D
leakage-mixture-monotonic keep eps D q qmax bound =
  +-mono-≤ (*-mono-≤-r keep bound) ≤-refl

leakage-preserves-ceiling :
  ∀ keep eps E D q qmax p0 → q ≤ qmax → keep * qmax + eps * D ≤ E * p0
  → keep * q + eps * D ≤ E * p0
leakage-preserves-ceiling keep eps E D q qmax p0 bound cap =
  ≤-trans (leakage-mixture-monotonic keep eps D q qmax bound) cap

-- Concrete setting-leakage tolerance certificate for A44's 124/21 bound!
--   At p_R(A44) <= 1737/2048, allow 1% mixture leakage (eps=1, keep=99, E=100):
--   99 * 1737 + 1 * 2048 = 171,963 + 2,048 = 174,011 <= 100 * 1741 = 174,100
--   And 1741/2048 = 0.850098 < p_C = 0.853553!
--   (1741/2048 = 1/2 + 717/2048; 717^2 = 514,089 < 2 * 512^2 = 524,288, slack 10,199!)
a44-1pct-leakage-margin : 99 * 1737 + 1 * 2048 + 89 ≡ 100 * 1741
a44-1pct-leakage-margin = refl

a44-1pct-leakage-still-below-complex : 717 * 717 + 10199 ≡ 2 * (512 * 512)
a44-1pct-leakage-still-below-complex = refl
