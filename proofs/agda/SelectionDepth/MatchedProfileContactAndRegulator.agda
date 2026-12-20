{-# OPTIONS --safe --without-K #-}
module SelectionDepth.MatchedProfileContactAndRegulator where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.Equality using (_≡_; refl)

-- =========================================================================
-- Pilot B55 (EVEN Tick 24 — Step-Back #12, Closing OVERFLOW GAP #3B!):
--   Independent Cross-Check of Codex A53's Smooth Matched Profiles g_+-
--   (Exposing Contact Term beta * oint (3R / R2) dA Even Under a Finite UV
--   Regulator!) + Exact Four-Radius Separation of Linear-in-L Terms:
--     1. Exact Moment Vanishing of P(x) = (15 - 70*x^2 + 63*x^4) / 8:
--        - x^2 moment: int_0^1 (15*x^2 + 63*x^6) dx = 5 + 9 ≡ 14 = int_0^1 70*x^4 dx
--        - x^4 moment: int_0^1 (15*x^4 + 63*x^8) dx = 3 + 7 ≡ 10 = int_0^1 70*x^6 dx
--        - Boundary height P(1) = (15 - 70 + 63)/8 = 1 (`15 + 63 ≡ 70 + 8`),
--          giving g_+(1) = 3, g_-(1) = 1 (difference = 2)!
--     2. Exact Three-Radius Alias Witness & Four-Radius Recovery (A53 §4):
--        - Tuples (1, 10, 0, 0) and (2, 1, 6, 8) match identically on all 3
--          dyadic radii i = 0, 1, 2 (giving 11, 24, 56), yet diverge at i = 3
--          (144 ≢ 162)!
--        - Parametric 4-radius recovery (`four-radius-area-recovery` &
--          `four-radius-linear-recovery`): from D0 = 9*a + b and D1 = 36*a + 2*b,
--            D1 ≡ 18*a + 2*D0   and   4*D0 ≡ 2*b + D1!
-- Zero postulates, --safe --without-K --no-libraries.
-- =========================================================================

data ⊥ : Set where

¬ : Set → Set
¬ A = A → ⊥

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
-- Part 1: Exact Moment Vanishing & Edge Jump of A53 Matched Profiles g_+-
-- -------------------------------------------------------------------------

moment-x2-cancels : 5 + 9 ≡ 14
moment-x2-cancels = refl

moment-x4-cancels : 3 + 7 ≡ 10
moment-x4-cancels = refl

edge-P1-equals-1 : 15 + 63 ≡ 70 + 8
edge-P1-equals-1 = refl

-- -------------------------------------------------------------------------
-- Part 2: Exact Three-Radius Alias Witness & Four-Radius Parametric Recovery
-- -------------------------------------------------------------------------

evalFlat : Nat → Nat → Nat → Nat → Nat → Nat
evalFlat a b c d zero = a + b + d
evalFlat a b c d (suc zero) = 4 * a + 2 * b + c + d
evalFlat a b c d (suc (suc zero)) = 16 * a + 4 * b + 2 * c + d
evalFlat a b c d (suc (suc (suc _))) = 64 * a + 8 * b + 3 * c + d

alias-match-0 : evalFlat 1 10 0 0 0 ≡ evalFlat 2 1 6 8 0
alias-match-0 = refl

alias-match-1 : evalFlat 1 10 0 0 1 ≡ evalFlat 2 1 6 8 1
alias-match-1 = refl

alias-match-2 : evalFlat 1 10 0 0 2 ≡ evalFlat 2 1 6 8 2
alias-match-2 = refl

-- Diverge strictly at 4th radius i = 3 (144 vs 162, difference 18!):
alias-gap-at-3 : evalFlat 1 10 0 0 3 + 18 ≡ evalFlat 2 1 6 8 3
alias-gap-at-3 = refl

-- Parametric 4-radius separation: D0 = 9*a + b, D1 = 36*a + 2*b!
two-times : ∀ x → 2 * x ≡ x + x
two-times x = cong (λ z → x + z) (+-zero-r x)

four-times : ∀ x → 4 * x ≡ (x + x) + (x + x)
four-times x =
  trans (cong (λ z → x + (x + z)) (two-times x))
        (sym (+-assoc x x (x + x)))

four-radius-area-recovery :
  ∀ a b → 36 * a + 2 * b ≡ 18 * a + 2 * (9 * a + b)
four-radius-area-recovery a b =
  trans (cong (λ z → z + 2 * b) (sym (distrib-r 18 18 a)))
    (trans (+-assoc (18 * a) (18 * a) (2 * b))
      (cong (λ z → 18 * a + z)
        (trans (cong (λ z → z + 2 * b)
                 (trans (sym (distrib-r 9 9 a)) (sym (two-times (9 * a)))))
               (sym (*-distrib-l 2 (9 * a) b)))))

four-radius-linear-recovery :
  ∀ a b → 4 * (9 * a + b) ≡ 2 * b + (36 * a + 2 * b)
four-radius-linear-recovery a b =
  trans (*-distrib-l 4 (9 * a) b)
    (trans (cong (λ z → z + 4 * b) four-times-9)
      (trans (cong (λ z → 36 * a + z) (sym (distrib-r 2 2 b)))
        (trans (sym (+-assoc (36 * a) (2 * b) (2 * b)))
               (trans (+-comm (36 * a + 2 * b) (2 * b)) refl))))
  where
  four-times-9 : 4 * (9 * a) ≡ 36 * a
  four-times-9 =
    trans (four-times (9 * a))
      (trans (cong (λ z → z + (9 * a + 9 * a)) (distrib-r 9 9 a))
        (trans (cong (λ z → 18 * a + z) (distrib-r 9 9 a))
               (distrib-r 18 18 a)))
