{-# OPTIONS --safe --without-K #-}

-- Sprint 3, turn 3. What "nothing is settled" gives for free.
--
--   one-empty           two accounts of a room in which all alternatives are alike, with
--                       the same total, are the same account. There is one empty state
--   nothing-impossible  in it no alternative has odds zero
--   weighs-itself       two roads lead to the same result: through matter (its weight twice)
--                       and through gravity (matter's weight, then gravity's own). If they
--                       agree, gravity's own weight is that of matter
module Opus.S3_EmptyRoom where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Opus.S2_AreaLaw using (sym; trans; cong; cong₂)
open import Opus.S2_MustAnswer using (⊥)
open import Opus.S2_FewerSentences using (Fin; first; next; sum)
open import Opus.S2_SamePrice using (cancel; same-price)

private
  absurd : {A : Set} → ⊥ → A
  absurd ()

  -- a number of equal parts: the parts are fixed by the total
  parts : ∀ n {a b} → suc n * a ≡ suc n * b → a ≡ b
  parts n {a} {b} e = go a b (trans (sym (flip n a)) (trans e (flip n b)))
    where
    zero-right : ∀ k → k * 0 ≡ 0
    zero-right zero = refl
    zero-right (suc k) = zero-right k
    swap : ∀ x y z → x + (y + z) ≡ y + (x + z)
    swap zero y z = refl
    swap (suc x) y z = trans (cong suc (swap x y z)) (step y (x + z))
      where
      step : ∀ y w → suc (y + w) ≡ y + suc w
      step zero w = refl
      step (suc y) w = cong suc (step y w)
    more : ∀ k a → k * suc a ≡ k + k * a
    more zero a = refl
    more (suc k) a = cong suc (trans (cong (a +_) (more k a)) (swap a k (k * a)))
    flip : ∀ n a → suc n * a ≡ a * suc n
    flip n zero = zero-right n
    flip n (suc a) = trans (more (suc n) a) (cong (suc n +_) (flip n a))
    go : ∀ a b → a * suc n ≡ b * suc n → a ≡ b
    go zero zero _ = refl
    go zero (suc b) ()
    go (suc a) zero ()
    go (suc a) (suc b) e = cong suc (go a b (cancel (suc n) e))

Alike : ∀ {n} → (Fin (suc n) → Nat) → Set
Alike odds = ∀ i → odds i ≡ odds first

total : ∀ n (odds : Fin (suc n) → Nat) → Alike odds → sum (suc n) odds ≡ suc n * odds first
total n odds alike = trans (adds (suc n) odds (λ _ → odds first) alike) (same-price {Fin 1} first (λ _ → odds first) (suc n) (λ _ → first) (λ _ → refl))
  where
  adds : ∀ k (f g : Fin k → Nat) → (∀ i → f i ≡ g i) → sum k f ≡ sum k g
  adds zero f g e = refl
  adds (suc k) f g e = cong₂ _+_ (e first) (adds k (λ i → f (next i)) (λ i → g (next i)) (λ i → e (next i)))

one-empty : ∀ n (f g : Fin (suc n) → Nat) → Alike f → Alike g → sum (suc n) f ≡ sum (suc n) g → ∀ i → f i ≡ g i
one-empty n f g af ag e i = trans (af i) (trans (parts n (trans (sym (total n f af)) (trans e (total n g ag)))) (sym (ag i)))

nothing-impossible : ∀ n (f : Fin (suc n) → Nat) → Alike f → (sum (suc n) f ≡ 0 → ⊥) → ∀ i → f i ≡ 0 → ⊥
nothing-impossible n f af some i none = some (trans (total n f af) (trans (cong (suc n *_) (trans (sym (af i)) none)) (nil (suc n))))
  where
  nil : ∀ k → k * 0 ≡ 0
  nil zero = refl
  nil (suc k) = nil k

weighs-itself : ∀ matter gravity → (matter ≡ 0 → ⊥) → matter * matter ≡ matter * gravity → gravity ≡ matter
weighs-itself zero gravity some e = absurd (some refl)
weighs-itself (suc m) gravity some e = sym (parts m e)
