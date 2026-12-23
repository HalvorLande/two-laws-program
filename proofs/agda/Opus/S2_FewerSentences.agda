{-# OPTIONS --safe --without-K #-}

-- Sprint 2, turn 19. Which sentences follow from the others.
--
--   same-however-described   if a pair is all there is, what one does to the other
--                            looks the same however the two are described
--   indecision-is-fair       what is alike in all descriptions can only do what is
--                            alike in all descriptions
--   grounds-fade             if the losses of many cells add up to no more than a given
--                            amount, some cell has lost less than its share
module Opus.S2_FewerSentences where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Opus.S2_AreaLaw using (sym; trans; cong; cong₂)
open import Opus.S2_MustAnswer using (⊥; pred; _≤_; +assoc; +comm; +suc)

-- ----------------------------------------------- two things and nothing else

record Pair : Set₁ where
  field
    State Change : Set
    turn : Change → State → State
    back : Change → Change
    undo : ∀ g s → turn g (turn (back g) s) ≡ s
    act : State → State → State              -- act b a: what a becomes when b acts on it
    -- there is nothing outside the pair to compare with
    no-outside : ∀ g b a → act (turn g b) (turn g a) ≡ turn g (act b a)

module _ (P : Pair) where
  open Pair P

  same-however-described : ∀ g b a → act (turn g b) a ≡ turn g (act b (turn (back g) a))
  same-however-described g b a =
    trans (cong (act (turn g b)) (sym (undo g a))) (no-outside g b (turn (back g) a))

  indecision-is-fair : ∀ b → (∀ g → turn g b ≡ b) → ∀ g a → act b (turn g a) ≡ turn g (act b a)
  indecision-is-fair b alike g a =
    trans (cong (λ z → act z (turn g a)) (sym (alike g))) (no-outside g b a)

-- ------------------------------------------------------------- in the small

data Fin : Nat → Set where
  first : ∀ {n} → Fin (suc n)
  next : ∀ {n} → Fin n → Fin (suc n)

sum : ∀ n → (Fin n → Nat) → Nat
sum zero f = 0
sum (suc n) f = f first + sum n (λ i → f (next i))

data _or_ (A B : Set) : Set where
  left : A → A or B
  right : B → A or B

compare : ∀ a b → (suc a ≤ b) or (b ≤ a)
compare a zero = right (a , refl)
compare zero (suc b) = left (b , refl)
compare (suc a) (suc b) with compare a b
... | left (k , e) = left (k , cong suc e)
... | right (k , e) = right (k , cong suc e)

private
  absurd : {A : Set} → ⊥ → A
  absurd ()

  self : ∀ a m → suc (m + a) ≡ m → ⊥
  self a zero ()
  self a (suc m) x = self a m (cong pred x)

  mix : ∀ a b c d → (a + b) + (c + d) ≡ (a + c) + (b + d)
  mix a b c d = trans (+assoc a b (c + d))
    (trans (cong (a +_) (trans (sym (+assoc b c d)) (trans (cong (_+ d) (+comm b c)) (+assoc c b d))))
      (sym (+assoc a c (b + d))))

  add : ∀ {a b c d} → a ≤ b → c ≤ d → (a + c) ≤ (b + d)
  add {a} {b} {c} {d} (k , p) (l , q) = k + l , trans (mix a c k l) (cong₂ _+_ p q)

-- Either some cell lost less than `share`, or together they lost at least n * share.
some-or-all : ∀ n share (loss : Fin n → Nat) →
  (Σ (Fin n) λ i → suc (loss i) ≤ share) or ((n * share) ≤ sum n loss)
some-or-all zero share loss = right (0 , refl)
some-or-all (suc n) share loss with compare (loss first) share
... | left small = left (first , small)
... | right big with some-or-all n share (λ i → loss (next i))
...   | left (i , small) = left (next i , small)
...   | right rest = right (add big rest)

grounds-fade : ∀ n share total (loss : Fin n → Nat) →
  sum n loss ≤ total → suc total ≤ (n * share) → Σ (Fin n) λ i → suc (loss i) ≤ share
grounds-fade n share total loss (k , p) (l , q) with some-or-all n share loss
... | left found = found
... | right (j , r) = absurd (self (l + (j + k)) total chain)
  where
  chain : suc (total + (l + (j + k))) ≡ total
  chain = trans (cong suc (sym (+assoc total l (j + k))))
    (trans (cong (_+ (j + k)) q) (trans (sym (+assoc (n * share) j k)) (trans (cong (_+ k) r) p)))
