{-# OPTIONS --safe --without-K #-}

-- Sprint 4, turn 15. Two kinds of matter, one on each side of the number that Einstein's equation wants.
--
--   mixed        the first kind has openness v + d and spread^2 v, so its spread is too small by d.
--                The second has openness s and spread^2 s + e, too large by e.
--                Take e of the first and d of the second. Then openness and spread^2 are equal, exactly
--   fixed-places where the area is that of fixed places, and the price per area is fixed, the ways cannot change.
--                So if a lump takes away ways, the places are not fixed
module Opus.S4_MixedKinds where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Opus.S2_AreaLaw using (sym; trans; cong; cong₂)
open import Opus.S2_MustAnswer using (⊥; +0; +assoc; +comm)

private
  swap : ∀ a b c d → (a + b) + (c + d) ≡ (a + c) + (b + d)
  swap a b c d = trans (+assoc a b (c + d)) (trans (cong (a +_) (trans (sym (+assoc b c d))
    (trans (cong (_+ d) (+comm b c)) (+assoc c b d)))) (sym (+assoc a c (b + d))))

  spread : ∀ k a b → k * (a + b) ≡ (k * a) + (k * b)
  spread zero a b = refl
  spread (suc k) a b = trans (cong ((a + b) +_) (spread k a b)) (swap a b (k * a) (k * b))

  by-zero : ∀ k → k * 0 ≡ 0
  by-zero zero = refl
  by-zero (suc k) = by-zero k

  by-suc : ∀ k n → k * suc n ≡ k + k * n
  by-suc zero n = refl
  by-suc (suc k) n = cong suc (trans (cong (n +_) (by-suc k n))
    (trans (sym (+assoc n k (k * n))) (trans (cong (_+ k * n) (+comm n k)) (+assoc k n (k * n)))))

  turn : ∀ a b → a * b ≡ b * a
  turn zero b = sym (by-zero b)
  turn (suc a) b = trans (cong (b +_) (turn a b)) (sym (by-suc b a))

mixed : ∀ v d s e → (e * (v + d)) + (d * s) ≡ (e * v) + (d * (s + e))
mixed v d s e = trans (cong (_+ d * s) (spread e v d))
  (trans (+assoc (e * v) (e * d) (d * s))
  (cong ((e * v) +_) (trans (+comm (e * d) (d * s))
  (trans (cong (d * s +_) (turn e d)) (sym (spread d s e))))))

fixed-places : ∀ (State : Set) (ways area : State → Nat) (price : Nat)
  → (∀ x → ways x ≡ price * area x) → ∀ x y → area x ≡ area y → (ways x ≡ ways y → ⊥) → ⊥
fixed-places State ways area price per x y same differ =
  differ (trans (per x) (trans (cong (price *_) same) (sym (per y))))
