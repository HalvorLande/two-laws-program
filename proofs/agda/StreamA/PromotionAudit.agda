{-# OPTIONS --safe --without-K #-}
module StreamA.PromotionAudit where

open import Agda.Builtin.Bool
open import Agda.Builtin.Nat using (Nat ; zero ; suc ; _+_)
open import Agda.Builtin.Equality

-- Conditional on access to the generating stream. No claim that f is computable.
Stream = Nat → Bool

tail : Stream → Stream
tail f i = f (suc i)

payout : Bool → Bool → Nat → Nat
payout false false x = x + x
payout true  true  x = x + x
payout _     _     x = 0

double : Nat → Nat
double x = x + x

win : ∀ b x → payout b b x ≡ double x
win false x = refl
win true  x = refl

pow2 : Nat → Nat
pow2 zero = 1
pow2 (suc n) = double (pow2 n)

-- Backward product of factors (hold d rounds, then bet all n rounds).
ledger : Stream → Stream → Nat → Nat → Nat
ledger p f (suc d) n = ledger (tail p) (tail f) d n
ledger p f zero zero = 1
ledger p f zero (suc n) = payout (p 0) (f 0) (ledger (tail p) (tail f) 0 n)

diagonal : ∀ f d n → ledger f f d n ≡ pow2 n
diagonal f (suc d) n = diagonal (tail f) d n
diagonal f zero zero = refl
diagonal f zero (suc n) rewrite diagonal (tail f) 0 n = win (f 0) (pow2 n)

-- At code length k the challenger already has twice the threshold
-- k + 1 bets after any finite delay.
promotion : ∀ f d k → ledger f f d (suc k) ≡ double (pow2 k)
promotion f d k = diagonal f d (suc k)

-- One bit per audit bucket, initially true. Natural counts are proof
-- instrumentation only. An observation emits the bit then flips it.
flip : Bool → Bool
flip true = false
flip false = true

inc : Bool → Nat → Nat
inc true n = suc n
inc false n = n

record Cell : Set where
  constructor cell
  field
    ones zeros : Nat
    next : Bool
open Cell

step : Cell → Cell
step (cell o z b) = cell (inc b o) (inc (flip b) z) (flip b)

data Balanced : Cell → Set where
  even : ∀ n → Balanced (cell n n true)
  odd  : ∀ n → Balanced (cell (suc n) n false)

preserve : ∀ {c} → Balanced c → Balanced (step c)
preserve (even n) = odd n
preserve (odd n) = even (suc n)

record Pair : Set where
  constructor pair
  field off on : Cell
open Pair

update : Bool → Pair → Pair
update false p = pair (step (off p)) (on p)
update true  p = pair (off p) (step (on p))

record Good (p : Pair) : Set where
  constructor good
  field
    left : Balanced (off p)
    right : Balanced (on p)

both : ∀ b {p} → Good p → Good (update b p)
both false (good l r) = good (preserve l) r
both true  (good l r) = good l (preserve r)

run : Stream → Nat → Pair
run a zero = pair (cell 0 0 true) (cell 0 0 true)
run a (suc n) = update (a n) (run a n)

bucket-invariant : ∀ a n → Good (run a n)
bucket-invariant a zero = good (even 0) (even 0)
bucket-invariant a (suc n) = both (a n) (bucket-invariant a n)
