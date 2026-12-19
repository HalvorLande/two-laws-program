{-# OPTIONS --safe --without-K #-}

-- Arbitrary backgrounds on a fast path of a surjective control system.
-- Sites are indexed by visits along the path. No spatial structure is
-- needed once the independence of earlier edits has been supplied.
module RecordGeometry.MovingGate where

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Bool using (Bool; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import LawV2.SelfContainmentGenerativity using (_×_; _,_; trans; sym; ⊤; tt)

module Control (State : Set) (blank : State)
               (tick back : State → State) (onto : ∀ x → tick (back x) ≡ x)
               (read : Nat → State → Bool) (edit : Nat → State → State)
               (opens : ∀ i x → read i (edit i x) ≡ true) where

  -- Same future gate readings along the selected moving path.
  Same : Nat → Nat → State → State → Set
  Same i zero x y = ⊤
  Same i (suc n) x y = (read i x ≡ read i y) × Same (suc i) n (tick x) (tick y)

  Pass : Nat → Nat → State → Set
  Pass i zero x = ⊤
  Pass i (suc n) x = (read i x ≡ true) × Pass (suc i) n (tick x)

  preserve : ∀ i n x y → Same i n x y → Pass i n x → Pass i n y
  preserve i zero x y _ _ = tt
  preserve i (suc n) x y (e , tail) (p , rest) =
    trans (sym e) p , preserve (suc i) n (tick x) (tick y) tail rest

  -- In the application edit changes a local cylinder. Its forward
  -- support misses every later read on this particular path.
  Fast = ∀ i n x → Same (suc i) n (tick x) (tick (edit i x))

  force : Fast → ∀ i n → Σ State (Pass i n)
  force fast i zero = blank , tt
  force fast i (suc n) with force fast (suc i) n
  ... | y , rest = edit i (back y) , opens i (back y) ,
      preserve (suc i) n (tick (back y)) (tick (edit i (back y)))
               (fast i n (back y)) (pull y rest)
    where
    pull : ∀ z → Pass (suc i) n z → Pass (suc i) n (tick (back z))
    pull z p rewrite onto z = p

  -- If an open gate copies the predecessor bit, the same control
  -- transmits either input. The quantifier over backgrounds is outside
  -- the quantifier over the two bits.
  module Wire (Payload : Set) (send : Nat → State → Payload → Payload)
              (sample : Nat → Payload → Bool)
              (copy : ∀ i x a → read i x ≡ true →
                      sample (suc i) (send i x a) ≡ sample i a) where
    run : Nat → Nat → State → Payload → Bool
    run i zero x a = sample i a
    run i (suc n) x a = run (suc i) n (tick x) (send i x a)

    follows : ∀ i n x → Pass i n x → ∀ a → run i n x a ≡ sample i a
    follows i zero x _ a = refl
    follows i (suc n) x (p , rest) a =
      trans (follows (suc i) n (tick x) rest (send i x a)) (copy i x a p)

    transmit : Fast → ∀ i n → Σ State (λ x → ∀ a → run i n x a ≡ sample i a)
    transmit fast i n with force fast i n
    ... | x , p = x , follows i n x p
