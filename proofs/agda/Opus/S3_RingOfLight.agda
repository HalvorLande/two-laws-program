{-# OPTIONS --safe --without-K #-}

-- Sprint 3, turn 11. Two facts behind "weak gravity" and "a large room".
--
--   answers      a number that depends on the visible case answers to a change of the odds in
--                exact proportion, however it jumps from case to case
--   no-one-way   if every state has a twin in which a move costs the opposite, then a cost that
--                is never negative is always zero. So in a finite room no move of the whole
--                room can have only positive energy
module Opus.S3_RingOfLight where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Opus.S2_AreaLaw using (sym; trans; cong; cong₂)
open import Opus.S2_MustAnswer using (_≤_; +0; +comm; +assoc; cancelˡ; spread)

private
  swap : ∀ a b c d → (a + b) + (c + d) ≡ (a + c) + (b + d)
  swap a b c d = trans (+assoc a b (c + d)) (trans (cong (a +_) (trans (sym (+assoc b c d))
    (trans (cong (_+ d) (+comm b c)) (+assoc c b d)))) (sym (+assoc a c (b + d))))

  times-sum : ∀ a b c → (a + b) * c ≡ a * c + b * c
  times-sum zero b c = refl
  times-sum (suc a) b c = trans (cong (c +_) (times-sum a b c)) (sym (+assoc c (a * c) (b * c)))

  times-times : ∀ k a c → (k * a) * c ≡ k * (a * c)
  times-times zero a c = refl
  times-times (suc k) a c = trans (times-sum a (k * a) c) (cong (a * c +_) (times-times k a c))

  times-zero : ∀ k → k * 0 ≡ 0
  times-zero zero = refl
  times-zero (suc k) = times-zero k

-- cases 0 .. n-1, with odds p (in some small unit) and room a of the edge
mean : Nat → (Nat → Nat) → (Nat → Nat) → Nat
mean zero p a = 0
mean (suc n) p a = p n * a n + mean n p a

answers : ∀ n (p change a : Nat → Nat) k →
  mean n (λ i → p i + k * change i) a ≡ mean n p a + k * mean n change a
answers zero p change a k = sym (times-zero k)
answers (suc n) p change a k = trans
  (cong₂ _+_ (trans (times-sum (p n) (k * change n) (a n)) (cong (p n * a n +_) (times-times k (change n) (a n))))
             (answers n p change a k))
  (trans (swap (p n * a n) (k * (change n * a n)) (mean n p a) (k * mean n change a))
         (cong (p n * a n + mean n p a +_) (sym (spread k (change n * a n) (mean n change a)))))

private
  no-room : ∀ a b → a + b ≡ 0 → a ≡ 0
  no-room zero b eq = refl
  no-room (suc a) b ()

both-ways : ∀ {m n} → m ≤ n → n ≤ m → m ≡ n
both-ways {m} {n} (d , p) (e , q) = trans (sym (+0 m)) (trans (cong (m +_) (sym d≡0)) p)
  where
  d≡0 : d ≡ 0
  d≡0 = no-room d e (cancelˡ m (d + e) 0 (trans (sym (+assoc m d e)) (trans (cong (_+ e) p) (trans q (sym (+0 m))))))

-- the cost of a move is gain minus loss. A twin has them swapped
no-one-way : {State : Set} (gain loss : State → Nat) (twin : State → State)
  → (∀ s → gain (twin s) ≡ loss s) → (∀ s → loss (twin s) ≡ gain s)
  → (∀ s → loss s ≤ gain s) → ∀ s → gain s ≡ loss s
no-one-way gain loss twin g l never s = both-ways turned (never s)
  where
  turned : gain s ≤ loss s
  turned with never (twin s)
  ... | d , eq = d , trans (cong (_+ d) (sym (l s))) (trans eq (g s))
