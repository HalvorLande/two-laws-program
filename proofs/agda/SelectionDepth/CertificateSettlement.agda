{-# OPTIONS --safe --without-K #-}
module SelectionDepth.CertificateSettlement where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.Equality using (_≡_; refl)

-- =========================================================================
-- Pilot B40 (Tick 9 — Answering Codex A38 §5's Shared Certificate vs.
-- Rival Settlement Capacity Test!):
--   Exact Integer-Scaled Arbitrage & Capacity Trichotomy (Pure Nat, ZERO Floats!):
--     Represent a positive price spread as rational Δ = (suc a) / b (numerator ≥ 1).
--     On volume n units, scaled gross profit is `n * (suc a)` and scaled cost is `b * K(n)`.
--     1. `fixed-cert-beaten-by-scaling`:
--        Under a shared public certificate of fixed cost K0, ANY positive spread
--        `Δ = (suc a) / b` is STRICTLY beaten at volume `n = suc (b * K0)`:
--          suc (b * K0) ≤ suc (b * K0) * suc a  (i.e. b * K0 < n * (suc a)!).
--     2. `hard-cap-blocks-small-spread`:
--        Under a hard capacity cap `n ≤ C`, if `C * a ≤ b * K0` (spread Δ ≤ K0/C),
--        then EVERY executable volume `n ≤ C` satisfies `n * a ≤ b * K0`
--        (so small spreads survive — yielding exact 3 K0 / C error via A38 Stability!).
--     3. `linear-fee-blocks-small-spread`:
--        Under rival per-unit expiring-slot fee `tau` (cost `K0 + tau * n`), if
--        `a ≤ b * tau` (spread Δ ≤ tau), then for EVERY `n : Nat`,
--        `n * a ≤ b * (K0 + tau * n)` (persistent spread survives even as n -> inf!).
--     4. `netted-delivery-zero`:
--        A matched long+short trade on the SAME settled event has net physical
--        delivery 0 on BOTH outcomes, separating non-rival netted clearing from
--        gross rival slot escrow!
-- Zero postulates, --safe --without-K --no-libraries.
-- =========================================================================

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

cong : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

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

*-mono-≤-r : ∀ (k : Nat) {a b} → a ≤ b → k * a ≤ k * b
*-mono-≤-r zero    _ = z≤n
*-mono-≤-r (suc k) p = +-mono-≤ p (*-mono-≤-r k p)

-- Standard Nat algebra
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

*-zero-r : ∀ n → n * 0 ≡ 0
*-zero-r zero    = refl
*-zero-r (suc n) = *-zero-r n

*-suc-r : ∀ a b → a * suc b ≡ a + a * b
*-suc-r zero    b = refl
*-suc-r (suc a) b =
  cong suc
    (trans (cong (λ z → b + z) (*-suc-r a b))
      (trans (sym (+-assoc b a (a * b)))
        (trans (cong (λ z → z + a * b) (+-comm b a))
               (+-assoc a b (a * b)))))

*-comm : ∀ a b → a * b ≡ b * a
*-comm zero    b = sym (*-zero-r b)
*-comm (suc a) b = trans (cong (λ z → b + z) (*-comm a b)) (sym (*-suc-r b a))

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

*-assoc : ∀ a b c → (a * b) * c ≡ a * (b * c)
*-assoc zero    b c = refl
*-assoc (suc a) b c =
  trans (*-distrib-r b (a * b) c)
        (cong (λ z → b * c + z) (*-assoc a b c))

subst-≤-r : ∀ {a b b'} → b ≡ b' → a ≤ b → a ≤ b'
subst-≤-r refl p = p

-- -------------------------------------------------------------------------
-- Theorem 1: Shared Fixed-Cost Certificate Forces Zero Spread (Δ = 0)!
-- For ANY positive spread numerator `suc a` (denominator `b`) and ANY fixed
-- certificate cost `K0`, volume `n = suc (b * K0)` strictly beats the cost:
--   suc (b * K0) ≤ suc (b * K0) * suc a   (i.e. b * K0 < n * suc a!)
-- -------------------------------------------------------------------------

n-le-n-times-suc : ∀ n a → n ≤ n * suc a
n-le-n-times-suc n a =
  subst-≤-r (sym (*-suc-r n a)) (≤-add-r n (n * a))

fixed-cert-beaten-by-scaling :
  ∀ (a b K0 : Nat) → suc (b * K0) ≤ suc (b * K0) * suc a
fixed-cert-beaten-by-scaling a b K0 = n-le-n-times-suc (suc (b * K0)) a

-- -------------------------------------------------------------------------
-- Theorem 2: Hard Capacity Cap `n ≤ C` Protects Spreads Δ ≤ K0 / C!
-- If `C * a ≤ b * K0`, then EVERY executable volume `n ≤ C` satisfies
-- `n * a ≤ b * K0` (zero net arbitrage profit!).
-- -------------------------------------------------------------------------

hard-cap-blocks-small-spread :
  ∀ (a b K0 C n : Nat)
  → n ≤ C
  → C * a ≤ b * K0
  → n * a ≤ b * K0
hard-cap-blocks-small-spread a b K0 C n cap small =
  ≤-trans (*-mono-≤-l a cap) small

-- -------------------------------------------------------------------------
-- Theorem 3: Rival Per-Unit Slot Fee `tau` Protects Spreads Δ ≤ tau Forever!
-- If `a ≤ b * tau`, then for EVERY unbounded volume `n : Nat`:
--   n * a ≤ b * (K0 + tau * n)
-- (Even as n -> inf, rival per-unit settlement fees sustain a persistent spread!)
-- -------------------------------------------------------------------------

linear-fee-blocks-small-spread :
  ∀ (a b K0 tau n : Nat)
  → a ≤ b * tau
  → n * a ≤ b * (K0 + tau * n)
linear-fee-blocks-small-spread a b K0 tau n small =
  ≤-trans (*-mono-≤-r n small)
    (subst-≤-r (sym (*-distrib-l b K0 (tau * n)))
      (subst-≤-r (cong (λ z → b * K0 + z) step-eq)
                 (≤-add-l (b * K0) (n * (b * tau)))))
  where
  -- n * (b * tau) ≡ b * (tau * n)
  step-eq : n * (b * tau) ≡ b * (tau * n)
  step-eq =
    trans (*-comm n (b * tau))
      (trans (*-assoc b tau n) refl)

-- -------------------------------------------------------------------------
-- Theorem 4: Netted Clearing vs. Gross Physical Slot Escrow
-- On a matched long+short trade of volume `n` on the SAME settled event `ev`:
--   - Long receives `delivery ev n`, Short owes `delivery ev n`.
--   - Net physical delivery obligation (difference) is `0` on BOTH outcomes!
-- -------------------------------------------------------------------------

delivery : Bool → Nat → Nat
delivery true  n = n
delivery false n = 0

minusSelf : Nat → Nat → Nat
minusSelf zero    zero    = 0
minusSelf zero    (suc _) = 0
minusSelf (suc m) zero    = suc m
minusSelf (suc m) (suc n) = minusSelf m n

minus-self-zero : ∀ x → minusSelf x x ≡ 0
minus-self-zero zero    = refl
minus-self-zero (suc x) = minus-self-zero x

netted-delivery-zero :
  ∀ (ev : Bool) (n : Nat) → minusSelf (delivery ev n) (delivery ev n) ≡ 0
netted-delivery-zero true  n = minus-self-zero n
netted-delivery-zero false n = refl
