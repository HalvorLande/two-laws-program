{-# OPTIONS --safe --without-K #-}

-- Step 20: electrons and protons (collab message 089).
--
-- Put our world next to a series of worlds in which the electric force has a
-- finite range n. Condition (a) says: whatever a finite viewpoint can test,
-- some world of the series gives the same outcome as ours.
--
--   1. carries-over: a law that holds for every test in all those worlds
--      also holds for every test in ours.
--   2. The limit of this. "Somewhere far away the field is gone" is true in
--      every world of the series and false in ours, although every single
--      test agrees. No finite viewpoint can test such a sentence.
--
-- Assumed as input: condition (a) itself, and the laws in the worlds with a
-- finite range (steps 9 and 13). That is physics and argued in the message.
module Opus.Range where

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import LawV2.SelfContainmentGenerativity using (¬_; subst)

module _ {Test Outcome : Set} (ours : Test → Outcome) (world : Nat → Test → Outcome) where

  Same : Set
  Same = ∀ t → Σ Nat λ n → world n t ≡ ours t

  carries-over : Same → (Lawful : Test → Outcome → Set)
    → (∀ n t → Lawful t (world n t)) → ∀ t → Lawful t (ours t)
  carries-over same Lawful law t with same t
  ... | n , equal = subst (Lawful t) equal (law n t)

data Field : Set where
  there gone : Field

-- The field at distance r when the range is n, and when it is endless.
within : Nat → Nat → Field
within n       zero    = there
within zero    (suc r) = gone
within (suc n) (suc r) = within n r

endless : Nat → Field
endless r = there

private
  reaches : ∀ r → within r r ≡ there
  reaches zero = refl
  reaches (suc r) = reaches r

  ends : ∀ n → within n (suc n) ≡ gone
  ends zero = refl
  ends (suc n) = ends n

  differ : ¬ (there ≡ gone)
  differ ()

every-test-agrees : Same endless within
every-test-agrees r = r , reaches r

each-one-ends : ∀ n → Σ Nat λ r → within n r ≡ gone
each-one-ends n = suc n , ends n

ours-does-not : ¬ (Σ Nat λ r → endless r ≡ gone)
ours-does-not (r , e) = differ e
