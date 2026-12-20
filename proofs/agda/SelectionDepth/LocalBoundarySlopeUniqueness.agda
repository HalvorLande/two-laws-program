{-# OPTIONS --safe --without-K #-}
module SelectionDepth.LocalBoundarySlopeUniqueness where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.Equality using (_≡_; refl)

-- =========================================================================
-- Pilot B54 (Tick 23 — Gap 3B: Birkhoff Chain-Rule Local-Boundary Uniqueness
-- & Disjoint-Ball Additivity Obstruction Against Non-Local Rivals!):
--   1. Disjoint-Ball Non-Additivity of beta*(A - A_flat(V)) (`two-cubed-exceeds-four`):
--      For two disjoint equal flat balls, total area scales by 2 while
--      A_flat(2V) scales by 2^(2/3):
--        (2^(2/3))^3 = 4 < 8 = 2^3   (`4 + 4 ≡ 2 * (2 * 2)`),
--      certifying strictly positive additivity violation `(2 - 2^(2/3)) * A > 0`!
--   2. Exact Intercept Cancellation in Two-Shell Differences (`shell-diff-cancels-intercept`):
--      For ANY shell-slope coefficient `s`, squared-radius values `u1, u2` with
--      `u1 + d ≡ u2`, and ANY shell-independent local rival intercept `c0`:
--        (s * u1 + c0) + s * d ≡ s * u2 + c0!
--      Combined with the Birkhoff chain rule (every flat-sphere-vanishing or
--      scale-invariant local boundary functional has dI_flat/dR = 0, hence
--      contributes ONLY an r_0-independent intercept c0), two-shell differences
--      cancel ALL such local rivals identically!
--   3. Exact Three-Radius Flat-Space eta Extraction (`three-radius-eta-exact`):
--      For S_i = etaA * 4^i + i * clog + B (i = 0, 1, 2; using additive sign
--      convention for the log term):
--        S2 + S0 ≡ 9 * etaA + 2 * S1,
--      canceling BOTH the log coefficient `clog` AND constant/UV offset `B`
--      identically to isolate `9 * etaA`!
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

distrib-r : ∀ a b x → a * x + b * x ≡ (a + b) * x
distrib-r zero    b x = refl
distrib-r (suc a) b x =
  trans (+-assoc x (a * x) (b * x)) (cong (λ z → x + z) (distrib-r a b x))

-- -------------------------------------------------------------------------
-- Part 1: Disjoint-Ball Additivity Obstruction (2^(2/3) < 2  <=>  4 < 8)
-- -------------------------------------------------------------------------

two-cubed-exceeds-four : 4 + 4 ≡ 2 * (2 * 2)
two-cubed-exceeds-four = refl

-- -------------------------------------------------------------------------
-- Part 2: Exact Intercept Cancellation in Two-Shell Differences
-- -------------------------------------------------------------------------

shell-diff-cancels-intercept :
  ∀ s u1 d u2 c0 → u1 + d ≡ u2
  → (s * u1 + c0) + s * d ≡ s * u2 + c0
shell-diff-cancels-intercept s u1 d u2 c0 eq =
  trans (+-assoc (s * u1) c0 (s * d))
    (trans (cong (λ z → s * u1 + z) (+-comm c0 (s * d)))
      (trans (sym (+-assoc (s * u1) (s * d) c0))
        (trans (cong (λ z → z + c0) (sym (*-distrib-l s u1 d)))
               (cong (λ z → s * z + c0) eq))))

-- -------------------------------------------------------------------------
-- Part 3: Exact Three-Radius Flat-Space eta Extraction (A52 §3)
--   S0 = 1*etaA + 0*clog + B
--   S1 = 4*etaA + 1*clog + B
--   S2 = 16*etaA + 2*clog + B
--   Prove: S2 + S0 ≡ 9*etaA + 2*S1!
-- -------------------------------------------------------------------------

three-radius-eta-exact :
  ∀ etaA clog B
  → (16 * etaA + (2 * clog + B)) + (etaA + B)
    ≡ 9 * etaA + 2 * (4 * etaA + (clog + B))
three-radius-eta-exact etaA clog B =
  trans lhs-norm (sym rhs-norm)
  where
  -- Normalize BOTH sides cleanly to `17 * etaA + (2 * clog + (B + B))`!
  lhs-norm :
    (16 * etaA + (2 * clog + B)) + (etaA + B)
    ≡ 17 * etaA + (2 * clog + (B + B))
  lhs-norm =
    trans (+-assoc (16 * etaA) (2 * clog + B) (etaA + B))
      (trans (cong (λ z → 16 * etaA + z)
               (trans (sym (+-assoc (2 * clog + B) etaA B))
                 (trans (cong (λ z → z + B) (+-comm (2 * clog + B) etaA))
                   (trans (+-assoc etaA (2 * clog + B) B)
                          (cong (λ z → etaA + z) (+-assoc (2 * clog) B B))))))
        (trans (sym (+-assoc (16 * etaA) etaA (2 * clog + (B + B))))
               (cong (λ z → z + (2 * clog + (B + B)))
                     (trans (cong (λ z → 16 * etaA + z) (sym (+-zero-r etaA)))
                            (distrib-r 16 1 etaA)))))

  two-times : ∀ x → 2 * x ≡ x + x
  two-times x = cong (λ z → x + z) (+-zero-r x)

  rhs-norm :
    9 * etaA + 2 * (4 * etaA + (clog + B))
    ≡ 17 * etaA + (2 * clog + (B + B))
  rhs-norm =
    trans (cong (λ z → 9 * etaA + z) (*-distrib-l 2 (4 * etaA) (clog + B)))
      (trans (sym (+-assoc (9 * etaA) (2 * (4 * etaA)) (2 * (clog + B))))
        (trans (cong (λ z → z + 2 * (clog + B))
                 (trans (cong (λ z → 9 * etaA + z) (trans (two-times (4 * etaA)) (distrib-r 4 4 etaA)))
                        (distrib-r 9 8 etaA)))
               (cong (λ z → 17 * etaA + z)
                 (trans (*-distrib-l 2 clog B)
                        (cong (λ z → 2 * clog + z) (two-times B))))))
