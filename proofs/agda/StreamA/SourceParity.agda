{-# OPTIONS --safe --without-K #-}
module StreamA.SourceParity where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)

data Sign : Set where
  pos neg : Sign

flip : Sign → Sign
flip pos = neg
flip neg = pos

infixl 6 _⊙_
_⊙_ : Sign → Sign → Sign
pos ⊙ a = a
neg ⊙ a = flip a

-- With announcement product -1, a positive joint eigenvalue product
-- makes the residual product negative. Residual = s_i t_i.
miss : Sign → Nat
miss pos = 0
miss neg = 1

bad : Sign → Nat
bad pos = 1
bad neg = 0

infix 4 _≤_
data _≤_ : Nat → Nat → Set where
  zz : ∀ {n} → 0 ≤ n
  ss : ∀ {a b} → a ≤ b → suc a ≤ suc b

residual : ∀ a b c → miss (a ⊙ b ⊙ c) ≤ miss a + (miss b + miss c)
residual pos pos pos = zz
residual pos pos neg = ss zz
residual pos neg pos = ss zz
residual pos neg neg = zz
residual neg pos pos = ss zz
residual neg pos neg = zz
residual neg neg pos = zz
residual neg neg neg = ss zz

-- A ticket carries both the joint eigensign triple and the residuals.
-- The equation states that the product changes sign under the announcement.
record Ticket : Set where
  constructor ticket
  field
    a b c t : Sign
    parity : a ⊙ b ⊙ c ≡ flip t
open Ticket

loss : Ticket → Nat
loss p = miss (a p) + (miss (b p) + miss (c p))

bound : ∀ p → bad (t p) ≤ loss p
bound (ticket a b c pos eq) with residual a b c
... | h rewrite eq = h
bound (ticket a b c neg eq) = zz

-- Tight control with both of the first two signs correct.
optimal : Sign → Ticket
optimal t = ticket pos pos (flip t) t refl

sharp : ∀ t → loss (optimal t) ≡ bad t
sharp pos = refl
sharp neg = refl

right : ∀ {a b} → a ≤ b → a ≤ suc b
right zz = zz
right (ss h) = ss (right h)

plus : ∀ {a b c d} → a ≤ b → c ≤ d → a + c ≤ b + d
plus {b = zero} zz q = q
plus {b = suc b} zz q = right (plus {b = b} zz q)
plus (ss h) q = ss (plus h q)

sum : (Ticket → Nat) → List Ticket → Nat
sum f [] = 0
sum f (x ∷ xs) = f x + sum f xs

flag : Ticket → Nat
flag x = bad (t x)

ledger : ∀ xs → sum flag xs ≤ sum loss xs
ledger [] = zz
ledger (p ∷ xs) = plus (bound p) (ledger xs)
