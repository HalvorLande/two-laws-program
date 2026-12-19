{-# OPTIONS --safe --without-K #-}

module SelectionDepth.BandwidthCutAndRetention where

------------------------------------------------------------------------
-- Wave 3 Target C (Task B20): Workload-Fixed Bandwidth Controls &
-- Observation-Sequence Retention Horizon (L = 1 vs L = 2 vs all L).
--
-- Machine-checks (zero postulates, --safe --without-K):
--  1. Workload-fixed communication comparison:
--     (a) Shared B-bit global consensus across K = suc K' modules:
--         a broadcast tree uses 2 * K' * B <= 2 * (suc K') * B (central hub),
--         so a hub gives NO asymptotic wiring advantage on shared consensus!
--     (b) Low-rank sufficient statistic (B < D_raw) across K >= 1 modules:
--         pre-compressed hub traffic 2 * K * B < 2 * K * D_raw.
--  2. Two 6-bit -> 5-bit permutation dynamics under observation sequences:
--     Represent a 6-bit word as (hi : Bool, lo5 : Fin32-via-5-bits):
--     (a) inc6 (increment mod 64):
--         - lumpable: low5 (inc6 s) depends ONLY on low5 s (1 successor)!
--         - forever-opaque: for ALL n : Nat,
--             low5 (iter n inc6 (false, x)) === low5 (iter n inc6 (true, x))!
--           Keeping ANY finite history of length L leaves hi permanently hidden!
--     (b) swap6 (swap top bit hi with bottom bit b0):
--         - two-successors: (false, x) and (true, x) have the SAME initial
--           low5 report x, yet DISTINCT next low5 reports!
--         - two-step-recovery: keeping just L = 2 consecutive low5 reports
--           UNIQUELY recovers the ENTIRE 6-bit initial state (hi, x)!
------------------------------------------------------------------------

data _≡_ {A : Set} (x : A) : A → Set where
  refl : x ≡ x

infix 4 _≡_

data ⊥ : Set where

¬_ : Set → Set
¬ A = A → ⊥

cong : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

data Bool : Set where
  false true : Bool

not : Bool → Bool
not false = true
not true  = false

_xor_ : Bool → Bool → Bool
false xor b = b
true  xor b = not b

_and_ : Bool → Bool → Bool
false and _ = false
true  and b = b

data ℕ : Set where
  zero : ℕ
  suc  : ℕ → ℕ

{-# BUILTIN NATURAL ℕ #-}

_+_ : ℕ → ℕ → ℕ
zero  + n = n
suc m + n = suc (m + n)

_*_ : ℕ → ℕ → ℕ
zero  * n = zero
suc m * n = n + (m * n)

infixl 6 _+_
infixl 7 _*_

data _≤_ : ℕ → ℕ → Set where
  z≤n : ∀ {n} → zero ≤ n
  s≤s : ∀ {m n} → m ≤ n → suc m ≤ suc n

infix 4 _≤_

_<_ : ℕ → ℕ → Set
m < n = suc m ≤ n

infix 4 _<_

≤-refl : ∀ {n} → n ≤ n
≤-refl {zero}  = z≤n
≤-refl {suc n} = s≤s ≤-refl

≤-trans : ∀ {a b c} → a ≤ b → b ≤ c → a ≤ c
≤-trans z≤n     _       = z≤n
≤-trans (s≤s p) (s≤s q) = s≤s (≤-trans p q)

≤-add-l : ∀ k {a b} → a ≤ b → k + a ≤ k + b
≤-add-l zero    p = p
≤-add-l (suc k) p = s≤s (≤-add-l k p)

≤-add-r : ∀ {a b} (k : ℕ) → a ≤ b → a + k ≤ b + k
≤-add-r {zero}  {zero}  k z≤n     = ≤-refl
≤-add-r {zero}  {suc b} k z≤n     = step-r k b
  where
    step-r : ∀ x y → x ≤ suc y + x
    step-r zero    y = z≤n
    step-r (suc x) y = s≤s (≤-trans (step-r x y) (shift y x))
      where
        shift : ∀ u v → suc u + v ≤ u + suc v
        shift zero    v = ≤-refl
        shift (suc u) v = s≤s (shift u v)
≤-add-r {suc a} {suc b} k (s≤s p) = s≤s (≤-add-r k p)

*-mono-l : ∀ {a b} (c : ℕ) → a ≤ b → a * c ≤ b * c
*-mono-l {zero}  {b}     c z≤n     = z≤n
*-mono-l {suc a} {suc b} c (s≤s p) = ≤-add-l c (*-mono-l c p)

*-mono-r : ∀ a {b c} → b ≤ c → a * b ≤ a * c
*-mono-r zero    p = z≤n
*-mono-r (suc a) p = ≤-trans (≤-add-r (a * _) p) (≤-add-l _ (*-mono-r a p))

------------------------------------------------------------------------
-- PART 1: Workload-Fixed Bandwidth Inequalities
------------------------------------------------------------------------

-- (a) Shared B-bit global consensus across K = suc K' modules:
--     Tree wire traffic (2 * K' * B) <= Hub wire traffic (2 * (suc K') * B)!
n≤suc : ∀ n → n ≤ suc n
n≤suc zero    = z≤n
n≤suc (suc n) = s≤s (n≤suc n)

tree-beats-hub-on-shared-consensus : ∀ K' B → (2 * K') * B ≤ (2 * suc K') * B
tree-beats-hub-on-shared-consensus K' B =
  *-mono-l B (*-mono-r 2 (n≤suc K'))

-- (b) Low-rank sufficient statistic (B < D_raw) across K = suc K' modules:
--     Pre-compressed traffic (2 * suc K' * B) < Raw traffic (2 * suc K' * D_raw)!
--     Proof: 2 * suc K' = suc (suc (K' + K')) >= 1, so strictness is preserved.
suc-mul-strict : ∀ m {a b} → a < b → suc m * a < suc m * b
suc-mul-strict m {a} {b} p =
  ≤-trans (≤-add-r (m * a) p) (≤-add-l b (*-mono-r m (≤-trans (n≤suc a) p)))

compressed-hub-saves-on-low-rank : ∀ K' {B D} → B < D → (2 * suc K') * B < (2 * suc K') * D
compressed-hub-saves-on-low-rank K' p = suc-mul-strict (K' + (suc K' + 0)) p

------------------------------------------------------------------------
-- PART 2: Exact 6-Bit -> 5-Bit Observation Sequences (inc6 vs swap6)
------------------------------------------------------------------------

record Word5 : Set where
  constructor w5
  field
    b4 b3 b2 b1 b0 : Bool

record Word6 : Set where
  constructor w6
  field
    hi  : Bool
    lo5 : Word5

low5 : Word6 → Word5
low5 = Word6.lo5

-- Exact 5-bit increment + carry-out (models mod-32 increment of low 5 bits)
inc5-word : Word5 → Word5
inc5-word (w5 b4 b3 b2 b1 b0) =
  let c0 = b0
      c1 = b1 and c0
      c2 = b2 and c1
      c3 = b3 and c2
  in w5 (b4 xor c3) (b3 xor c2) (b2 xor c1) (b1 xor c0) (not b0)

inc5-carry : Word5 → Bool
inc5-carry (w5 b4 b3 b2 b1 b0) = b4 and (b3 and (b2 and (b1 and b0)))

-- Regime 1: Increment mod 64
inc6 : Word6 → Word6
inc6 (w6 h x) = w6 (h xor inc5-carry x) (inc5-word x)

-- Regime 2: Swap top bit (bit 5 = hi) and bottom bit (bit 0 = b0)
swap6 : Word6 → Word6
swap6 (w6 h (w5 b4 b3 b2 b1 b0)) = w6 b0 (w5 b4 b3 b2 b1 h)

-- Iterate a state transition n times
iter : {A : Set} → ℕ → (A → A) → A → A
iter zero    f x = x
iter (suc n) f x = iter n f (f x)

-- Theorem 2a: inc6 is strictly lumpable (next low5 depends ONLY on current low5!)
inc6-lumpable : ∀ h1 h2 x → low5 (inc6 (w6 h1 x)) ≡ low5 (inc6 (w6 h2 x))
inc6-lumpable h1 h2 x = refl

-- Theorem 2b: inc6 is FOREVER opaque across EVERY finite retention horizon n!
inc6-forever-opaque : ∀ n h1 h2 x →
  low5 (iter n inc6 (w6 h1 x)) ≡ low5 (iter n inc6 (w6 h2 x))
inc6-forever-opaque zero    h1 h2 x = refl
inc6-forever-opaque (suc n) h1 h2 x =
  inc6-forever-opaque n (h1 xor inc5-carry x) (h2 xor inc5-carry x) (inc5-word x)

-- Theorem 2c: swap6 has 2 distinct next visible reports from the SAME initial low5!
false≢true : ¬ (false ≡ true)
false≢true ()

swap6-two-successors : ∀ x → ¬ (low5 (swap6 (w6 false x)) ≡ low5 (swap6 (w6 true x)))
swap6-two-successors (w5 b4 b3 b2 b1 b0) eq = false≢true (cong Word5.b0 eq)

-- Theorem 2d: swap6 is 100% RECOVERABLE from just L = 2 consecutive low5 reports!
-- If two 6-bit initial states s1, s2 share BOTH low5(s) AND low5(swap6 s),
-- then s1 === s2!
swap6-two-step-recovery : ∀ s1 s2 →
  low5 s1 ≡ low5 s2 →
  low5 (swap6 s1) ≡ low5 (swap6 s2) →
  s1 ≡ s2
swap6-two-step-recovery
  (w6 h1 (w5 a4 a3 a2 a1 a0))
  (w6 h2 (w5 c4 c3 c2 c1 c0))
  refl eq1 = cong (λ h → w6 h (w5 a4 a3 a2 a1 a0)) (cong Word5.b0 eq1)
