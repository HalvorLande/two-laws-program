{-# OPTIONS --safe --without-K #-}

-- An exchange can be reversible without being free. Endpoints index
-- stored energy, not species identity. Equal endpoint energy suffices.
module RecordGeometry.ClosedExchange where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.Equality using (_≡_; refl)

data Empty : Set where

private
  variable a b c d e x y z : Nat

  sym : a ≡ b → b ≡ a
  sym refl = refl

  trans : a ≡ b → b ≡ c → a ≡ c
  trans refl eq = eq

  cong : (f : Nat → Nat) → a ≡ b → f a ≡ f b
  cong f refl = refl

  assoc : ∀ i j k → (i + j) + k ≡ i + (j + k)
  assoc zero _ _ = refl
  assoc (suc i) j k = cong suc (assoc i j k)

  right : ∀ i → i + zero ≡ i
  right zero = refl
  right (suc i) = cong suc (right i)

  shift : ∀ i j → i + suc j ≡ suc (i + j)
  shift zero _ = refl
  shift (suc i) j = cong suc (shift i j)

  swap : ∀ i j → i + j ≡ j + i
  swap zero j = sym (right j)
  swap (suc i) j = trans (cong suc (swap i j)) (sym (shift j i))

  cancel : ∀ i → i + a ≡ i + b → a ≡ b
  cancel zero h = h
  cancel (suc i) h = cancel i (inject h)
    where
    inject : ∀ {r s} → suc r ≡ suc s → r ≡ s
    inject refl = refl

-- Chain start finish deposits withdrawals
data Chain : Nat → Nat → Nat → Nat → Set where
  stop : Chain x x 0 0
  link : x + a ≡ y + b → Chain y z c d → Chain x z (a + c) (b + d)

balance : Chain x y a b → x + a ≡ y + b
balance stop = refl
balance (link {x} {a} {y} {b} {z} {c} {d} h rest)
  rewrite sym (assoc x a c) | h | assoc y b c | swap b c
        | sym (assoc y c b) | balance rest | assoc z d b | swap d b = refl

closed : Chain x x a b → a ≡ b
closed {x} trail = cancel x (balance trail)

-- Fixed counts. A has energy 2 at either site, B has energy 2 or 3.
-- Carry A to the crest, exchange with a deposit, bring B back and
-- withdraw its lost energy, then exchange B for A at the base.
paid : Chain 2 2 1 1
paid = link {a = 0} {y = 2} {b = 0} refl
      (link {a = 1} {y = 3} {b = 0} refl
      (link {a = 0} {y = 2} {b = 1} refl
      (link {a = 0} {y = 2} {b = 0} refl stop)))

no-free-profit : Chain 2 2 0 1 → Empty
no-free-profit t with closed t
... | ()

-- Zero-work local conversions, different integer lots at the two sites.
crest : 3 * 2 ≡ 2 * 3
crest = refl

base : 1 * 2 ≡ 1 * 2
base = refl

unequal-ratios : 2 * 2 ≡ 2 * 3 → Empty
unequal-ratios ()

-- Periodic flux balance on a strip, after shifting signed face fluxes by
-- a common constant and clearing denominators. With no compensating sink,
-- a nonnegative source must have zero total on a closed chain.
no-source : Chain x x a 0 → a ≡ 0
no-source = closed
