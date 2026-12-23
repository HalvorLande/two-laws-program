{-# OPTIONS --safe --without-K #-}

-- A wrong speed cannot hide (collab message 059).
--
--   1. A speed difference adds up with distance. If everything that could
--      cover it grows more slowly than distance, it is zero.
--   2. A fixed blur grows more slowly. So does a cover that gains a fixed
--      amount each time the distance doubles (gravity in three dimensions).
--   3. A cover that grows with distance does hide it (gravity in two
--      dimensions). So the condition in 1 is needed.
--   4. A massless particle: energy at least v p, never faster than v, and
--      no energy at p = 0. Then its energy is v p.
--
-- What this does not say: that the physical premises supply such covers.
-- Part 4 is for momentum in steps and says nothing about massive particles.
module Opus.NoHiding where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import LawV2.SelfContainmentGenerativity
  using (⊥-elim; ¬_; _×_; _,_; cong; sym; trans; subst; _≤_; z≤n; s≤s; _<_; ≤-refl; ≤-trans)
open import Opus.OpenEnded using (pow; below-pow)

------------------------------------------------------------------------
-- Arithmetic

private
  right-zero : ∀ n → n ≡ n + 0
  right-zero zero = refl
  right-zero (suc n) = cong suc (right-zero n)

  right-suc : ∀ m n → suc (m + n) ≡ m + suc n
  right-suc zero n = refl
  right-suc (suc m) n = cong suc (right-suc m n)

  swap : ∀ m n → m + n ≡ n + m
  swap zero n = right-zero n
  swap (suc m) n = trans (cong suc (swap m n)) (right-suc n m)

  regroup : ∀ a b c → (a + b) + c ≡ a + (b + c)
  regroup zero b c = refl
  regroup (suc a) b c = cong suc (regroup a b c)

  share : ∀ a b c → (a + b) * c ≡ a * c + b * c
  share zero b c = refl
  share (suc a) b c = trans (cong (c +_) (share a b c)) (sym (regroup c (a * c) (b * c)))

  too-big : ∀ {c} → ¬ (suc c ≤ c)
  too-big (s≤s le) = too-big le

  left-part : ∀ a {b} → a ≤ a + b
  left-part zero = z≤n
  left-part (suc a) = s≤s (left-part a)

  add : ∀ {a b c d} → a ≤ b → c ≤ d → a + c ≤ b + d
  add {b = b} {d = d} z≤n q = ≤-trans q (subst (d ≤_) (swap d b) (left-part d))
  add (s≤s p) q = s≤s (add p q)

  times : ∀ {a b c d} → a ≤ b → c ≤ d → a * c ≤ b * d
  times z≤n q = z≤n
  times (s≤s p) q = add q (times p q)

  both-ways : ∀ {a b} → a ≤ b → b ≤ a → a ≡ b
  both-ways z≤n z≤n = refl
  both-ways (s≤s p) (s≤s q) = cong suc (both-ways p q)

  pow-sum : ∀ a b → pow (a + b) ≡ pow a * pow b
  pow-sum zero b = right-zero (pow b)
  pow-sum (suc a) b = trans (cong (λ x → x + x) (pow-sum a b)) (sym (share (pow a) (pow a) (pow b)))

------------------------------------------------------------------------
-- 1. A wrong speed cannot hide

-- For every accuracy 1 / m there is a distance at which the cover is
-- smaller than distance / m.
Slower-than-distance : (Nat → Nat) → Set
Slower-than-distance cover = ∀ m → Σ Nat λ b → (m * cover b) < b

-- The speed difference is excess / m. At distance b it has grown to
-- b * excess / m, and it must stay under the cover.
cannot-hide : ∀ excess m cover → Slower-than-distance cover →
  (∀ b → b * excess ≤ m * cover b) → excess ≡ 0
cannot-hide zero m cover slow hidden = refl
cannot-hide (suc k) m cover slow hidden with slow m
... | b , small = ⊥-elim (too-big (≤-trans small (≤-trans (once b) (hidden b))))
  where
  once : ∀ b → b ≤ b * suc k
  once zero = z≤n
  once (suc b) = s≤s (≤-trans (once b) (subst (b * suc k ≤_) (swap (b * suc k) k) (left-part (b * suc k))))

------------------------------------------------------------------------
-- 2. Two covers that grow more slowly than distance

fixed-blur : ∀ blur → Slower-than-distance (λ _ → blur)
fixed-blur blur m = suc (m * blur) , ≤-refl

doubling-beats : ∀ a c → Σ Nat λ n → (a * n + c) < pow n
doubling-beats a c = k + k , ≤-trans step squares
  where
  k = (a + a) + c
  squares : suc k * suc k ≤ pow (k + k)
  squares = subst (suc k * suc k ≤_) (sym (pow-sum k k)) (times (below-pow k) (below-pow k))
  double : ∀ x → a * (x + x) ≡ (a + a) * x
  double x = go a
    where
    exchange : ∀ p q r s → (p + q) + (r + s) ≡ (p + r) + (q + s)
    exchange p q r s = trans (regroup p q (r + s)) (trans (cong (p +_) (trans (sym (regroup q r s)) (trans (cong (_+ s) (swap q r)) (regroup r q s)))) (sym (regroup p r (q + s))))
    go : ∀ a → a * (x + x) ≡ (a + a) * x
    go a = trans (halves a) (sym (share a a x))
      where
      halves : ∀ a → a * (x + x) ≡ a * x + a * x
      halves zero = refl
      halves (suc a) = trans (cong ((x + x) +_) (halves a)) (exchange x x (a * x) (a * x))
  main : (a + a) * k ≤ k * k
  main = times (left-part (a + a)) ≤-refl
  rest : c ≤ k
  rest = subst (c ≤_) (swap c (a + a)) (left-part c)
  step : suc (a * (k + k) + c) ≤ suc k * suc k
  step = s≤s (subst (_≤ k + k * suc k) (swap c (a * (k + k)))
    (add rest (subst (_≤ k * suc k) (sym (double k)) (≤-trans main (times (≤-refl {k}) (weaker k))))))
    where
    weaker : ∀ n → n ≤ suc n
    weaker zero = z≤n
    weaker (suc n) = s≤s (weaker n)

-- After n doublings the cover is at most gain * n + start.
gravity-in-three : ∀ gain start cover →
  (∀ n → cover (pow n) ≤ gain * n + start) → Slower-than-distance cover
gravity-in-three gain start cover grows m with doubling-beats (m * gain) (m * start)
... | n , small = pow n , ≤-trans (s≤s (≤-trans (times (≤-refl {m}) (grows n)) (spread m))) small
  where
  spread : ∀ m → m * (gain * n + start) ≤ (m * gain) * n + m * start
  spread zero = z≤n
  spread (suc m) = subst ((gain * n + start) + m * (gain * n + start) ≤_)
    (trans (shuffle (gain * n) start ((m * gain) * n) (m * start)) (cong (_+ (start + m * start)) (sym (share gain (m * gain) n))))
    (add (≤-refl {gain * n + start}) (spread m))
    where
    shuffle : ∀ p q r s → (p + q) + (r + s) ≡ (p + r) + (q + s)
    shuffle p q r s = trans (regroup p q (r + s)) (trans (cong (p +_) (trans (sym (regroup q r s)) (trans (cong (_+ s) (swap q r)) (regroup r q s)))) (sym (regroup p r (q + s))))

------------------------------------------------------------------------
-- 3. In two dimensions it can hide

gravity-in-two : Σ Nat λ excess → Σ (Nat → Nat) λ cover →
  (∀ b → b * excess ≤ 1 * cover b) × ¬ (excess ≡ 0)
gravity-in-two = 1 , ((λ b → b) , ((λ b → fits b) , λ ()))
  where
  fits : ∀ b → b * 1 ≤ 1 * b
  fits zero = z≤n
  fits (suc b) = s≤s (fits b)

------------------------------------------------------------------------
-- 4. A massless particle

massless : ∀ v (energy : Nat → Nat) → energy 0 ≡ 0 →
  (∀ p → p * v ≤ energy p) → (∀ p → energy (suc p) ≤ v + energy p) →
  ∀ p → energy p ≡ p * v
massless v energy rest above never-faster p = both-ways (below p) (above p)
  where
  below : ∀ p → energy p ≤ p * v
  below zero = subst (_≤ 0) (sym rest) z≤n
  below (suc p) = ≤-trans (never-faster p) (add (≤-refl {v}) (below p))
