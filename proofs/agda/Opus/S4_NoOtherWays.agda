{-# OPTIONS --safe --without-K #-}

-- Sprint 4, turn 13. What the area of an edge counts, when rooms cross.
--
--   beside        if each alternative of a room gets the same ways added beside it, and the results are alike,
--                 then the alternatives were alike before. So ways that do not follow what is there make nothing even
--   same-answer   one whole, made of the overlap a, the rest b of room 1, the rest c of room 2, and all else d.
--                 The overlap is found with the same odds from room 1 as from room 2
--   sharp-twice   if different costs have different odds, a question with a sharp cost in both rooms has the same cost in both
module Opus.S4_NoOtherWays where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Opus.S2_AreaLaw using (sym; trans; cong; cong₂)
open import Opus.S2_MustAnswer using (+0; +assoc; +comm; cancelˡ)

private
  swap : ∀ a b c d → (a + b) + (c + d) ≡ (a + c) + (b + d)
  swap a b c d = trans (+assoc a b (c + d)) (trans (cong (a +_) (trans (sym (+assoc b c d))
    (trans (cong (_+ d) (+comm b c)) (+assoc c b d)))) (sym (+assoc a c (b + d))))

  nothing : ∀ q t → 0 ≡ suc q * suc t → ∀ {A : Set} → A
  nothing q t ()

beside : ∀ p q t → p * suc t ≡ q * suc t → p ≡ q
beside zero zero t e = refl
beside zero (suc q) t e = nothing q t e
beside (suc p) zero t e = nothing p t (sym e)
beside (suc p) (suc q) t e = cong suc (beside p q t (cancelˡ (suc t) (p * suc t) (q * suc t) e))

sum : Nat → (Nat → Nat) → Nat
sum zero f = 0
sum (suc n) f = f n + sum n f

private
  same : ∀ n {f g : Nat → Nat} → (∀ i → f i ≡ g i) → sum n f ≡ sum n g
  same zero e = refl
  same (suc n) e = cong₂ _+_ (e n) (same n e)

  none : ∀ n → sum n (λ _ → 0) ≡ 0
  none zero = refl
  none (suc n) = none n

  add : ∀ n f g → sum n (λ i → f i + g i) ≡ sum n f + sum n g
  add zero f g = refl
  add (suc n) f g = trans (cong ((f n + g n) +_) (add n f g)) (swap (f n) (g n) (sum n f) (sum n g))

  turn : ∀ n m (f : Nat → Nat → Nat) → sum n (λ i → sum m (f i)) ≡ sum m (λ j → sum n (λ i → f i j))
  turn zero m f = sym (none m)
  turn (suc n) m f = trans (cong (sum m (f n) +_) (turn n m f)) (sym (add m (f n) (λ j → sum n (λ i → f i j))))

module Whole (B C D : Nat) (odds : Nat → Nat → Nat → Nat → Nat) where

  room1 : Nat → Nat → Nat
  room1 a b = sum C (λ c → sum D (odds a b c))

  room2 : Nat → Nat → Nat
  room2 a c = sum B (λ b → sum D (odds a b c))

  same-answer : ∀ a → sum B (room1 a) ≡ sum C (room2 a)
  same-answer a = turn B C (λ b c → sum D (odds a b c))

sharp-twice : ∀ (Cost Odds : Set) (odds : Cost → Odds) → (∀ {c d} → odds c ≡ odds d → c ≡ d)
  → ∀ (seen : Odds) c₁ c₂ → odds c₁ ≡ seen → odds c₂ ≡ seen → c₁ ≡ c₂
sharp-twice Cost Odds odds one seen c₁ c₂ p q = one (trans p (sym q))
