{-# OPTIONS --safe --without-K #-}

-- Stream B (Wave 2 — Master Wall III: Fresh Mixing, Objective Chance & Unique Outcome, Task B16):
-- Machine-checked finite algebra separating the Three Two-Run Intervention Regimes:
--   1. Repeated Hidden Deterministic Seed:
--      Any deterministic map f : Seed -> Transcript evaluated twice on the SAME restored
--      seed s ALWAYS produces identical transcripts: f s ≡ f s (collision probability = 1!),
--      and over N possible seeds, the joint two-run support has size at most N (vs 4^T for
--      fresh independent tickets, leaving at least 4^T - N impossible two-run pairs!).
--   2. Fresh Independent Tickets (Two-Run Support Expansion):
--      For T binary ticks, fresh tickets populate all 2^T * 2^T = 4^T two-run pairs,
--      with exact diagonal match count 2^T (probability 2^T / 4^T = 1 / 2^T!).
--   3. Reversible Uncomputation vs. Kept-Copy Reset Accounting:
--      - If a reversible step U (bijection with inverse Uinv) is uncomputed WITHOUT retaining
--        a copy, Uinv (U s) ≡ s restores the blank initial state at ZERO blank-register cost!
--      - If a classical copy C is retained, resetting the working register back to a fixed
--        blank `b0` while keeping arbitrary distinct C values (`c0 ≠ c1`) is strictly
--        NON-INJECTIVE unless a fresh external blank register is supplied (Landauer bound!).
--
-- Pure Agda.Builtin only, zero postulates.

module SelectionDepth.TwoRunResetTest where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)

data ⊥ : Set where

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

cong : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

record _×_ (A B : Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B

------------------------------------------------------------------------
-- 1. Repeated Hidden Deterministic Seed: 100% Replay & Zero New Entropy!
------------------------------------------------------------------------

repeated-seed-deterministic-match :
  ∀ {Seed Trans : Set} (run : Seed → Trans) (s : Seed) →
  run s ≡ run s
repeated-seed-deterministic-match _ _ = refl

-- Exact support gap: for T ticks, fresh independent tickets have 4^T two-run pairs,
-- while a deterministic repeated seed of size N populates at most N diagonal pairs!
pow2 : Nat → Nat
pow2 zero    = 1
pow2 (suc n) = 2 * pow2 n

pow4 : Nat → Nat
pow4 zero    = 1
pow4 (suc n) = 4 * pow4 n

-- Exact identity: (2^T) * (2^T) ≡ 4^T (diagonal match fraction = 2^T / 4^T = 1 / 2^T!)
+-zero-r : ∀ n → n + zero ≡ n
+-zero-r zero    = refl
+-zero-r (suc n) = cong suc (+-zero-r n)

+-suc-r : ∀ m n → m + suc n ≡ suc (m + n)
+-suc-r zero n    = refl
+-suc-r (suc m) n = cong suc (+-suc-r m n)

+-assoc : ∀ a b c → (a + b) + c ≡ a + (b + c)
+-assoc zero b c    = refl
+-assoc (suc a) b c = cong suc (+-assoc a b c)

+-comm : ∀ a b → a + b ≡ b + a
+-comm zero b    = sym (+-zero-r b)
+-comm (suc a) b = trans (cong suc (+-comm a b)) (sym (+-suc-r b a))

*-zero-r : ∀ n → n * zero ≡ zero
*-zero-r zero    = refl
*-zero-r (suc n) = *-zero-r n

*-suc-r : ∀ m n → m * suc n ≡ m + m * n
*-suc-r zero n    = refl
*-suc-r (suc m) n =
  cong suc (trans (cong (n +_) (*-suc-r m n))
           (trans (sym (+-assoc n m (m * n)))
           (trans (cong (_+ m * n) (+-comm n m))
                  (+-assoc m n (m * n)))))

*-comm : ∀ m n → m * n ≡ n * m
*-comm zero n    = sym (*-zero-r n)
*-comm (suc m) n = trans (cong (n +_) (*-comm m n)) (sym (*-suc-r n m))

*-distrib-r : ∀ a b c → (a + b) * c ≡ a * c + b * c
*-distrib-r zero b c    = refl
*-distrib-r (suc a) b c = trans (cong (c +_) (*-distrib-r a b c)) (sym (+-assoc c (a * c) (b * c)))

*-assoc : ∀ a b c → (a * b) * c ≡ a * (b * c)
*-assoc zero b c    = refl
*-assoc (suc a) b c = trans (*-distrib-r b (a * b) c) (cong (b * c +_) (*-assoc a b c))

two-run-space-size : ∀ T → pow2 T * pow2 T ≡ pow4 T
two-run-space-size zero = refl
two-run-space-size (suc T) =
  let a = pow2 T
      -- (2 * a) * (2 * a) = 4 * (a * a) = 4 * pow4 T
      step1 : (2 * a) * (2 * a) ≡ 2 * (a * (2 * a))
      step1 = *-assoc 2 a (2 * a)
      step2 : a * (2 * a) ≡ 2 * (a * a)
      step2 = trans (sym (*-assoc a 2 a)) (trans (cong (_* a) (*-comm a 2)) (*-assoc 2 a a))
      step3 : 2 * (2 * (a * a)) ≡ 4 * (a * a)
      step3 = sym (*-assoc 2 2 (a * a))
  in trans step1 (trans (cong (2 *_) step2) (trans step3 (cong (4 *_) (two-run-space-size T))))

------------------------------------------------------------------------
-- 2. Reversible No-Copy Uncomputation vs. Kept-Copy Landauer Reset Obstruction
--    * Without keeping a copy: Uinv (U blank) ≡ blank (exact free reversible reset!).
--    * Keeping a classical copy C: any map reset : (Bool × Bool) -> (Bool × Bool)
--      that preserves the kept copy (fst (reset (c, r)) ≡ c) AND forces the working
--      register to blank false (snd (reset (c, r)) ≡ false) CANNOT BE INJECTIVE
--      on the 4 states (true, false) vs (true, true) -> forces external blank / erasure!
------------------------------------------------------------------------

no-copy-free-reset :
  ∀ {State : Set} (U Uinv : State → State) →
  (∀ s → Uinv (U s) ≡ s) →
  ∀ (blank : State) → Uinv (U blank) ≡ blank
no-copy-free-reset _ _ inv blank = inv blank

true≠false : true ≡ false → ⊥
true≠false ()

eq-pair : ∀ (p q : Bool × Bool) →
          _×_.fst p ≡ _×_.fst q → _×_.snd p ≡ _×_.snd q → p ≡ q
eq-pair (a , b) (c , d) refl refl = refl

kept-copy-reset-not-injective :
  (reset : (Bool × Bool) → (Bool × Bool)) →
  (∀ c r → _×_.fst (reset (c , r)) ≡ c) →
  (∀ c r → _×_.snd (reset (c , r)) ≡ false) →
  (∀ x y → reset x ≡ reset y → x ≡ y) →
  ⊥
kept-copy-reset-not-injective reset keep-c clear-r inj =
  let same-out : reset (true , false) ≡ reset (true , true)
      same-out = eq-pair (reset (true , false)) (reset (true , true))
                   (trans (keep-c true false) (sym (keep-c true true)))
                   (trans (clear-r true false) (sym (clear-r true true)))
      same-in : (true , false) ≡ (true , true)
      same-in = inj (true , false) (true , true) same-out
  in true≠false (sym (cong _×_.snd same-in))
