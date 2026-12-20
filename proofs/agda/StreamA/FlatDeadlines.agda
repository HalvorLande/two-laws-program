{-# OPTIONS --safe --without-K #-}
module StreamA.FlatDeadlines where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import LawV2.SelfContainmentGenerativity
  using (⊥; ¬_; _×_; _,_; cong; sym; trans; _≤_; z≤n; s≤s; ≤-refl)
open import Wall1.FlatHistory
open import Wall1.FlatIndependence using (History; independence; flash)
import Wall1.FlatRecurrence as R

-- Two fully productive histories. Only the first commitment differs.
prefix : Bool → (Nat → Bool) → Nat → Bool
prefix b f zero = b
prefix b f (suc t) = f t

silent : Bool → Nat → Bool
silent b = prefix b (λ _ → false)

light : (Nat → Bool) → Nat → Bool
light f n = flash (issue (path f n) (f n))

dark : ∀ b n → light (silent b) n ≡ false
dark b zero = refl
dark b (suc n) with path (silent b) (suc n)
... | state h c with head c
...   | false = refl
...   | true = refl

different : (Nat → Bool) → Bool
different f with f 0
... | false = f 1
... | true with f 1
...   | false = true
...   | true = false

-- Extensional recovery even from the entire actual lamp trace would
-- imply that agreement on every observation determines the answer.
Determined : Set
Determined = ∀ f g → History f → History g →
             (∀ n → light f n ≡ light g n) → different f ≡ different g

no-lamp-decoder : ¬ Determined
no-lamp-decoder decode with decode (silent false) (silent true)
  (independence _) (independence _) (λ n → trans (dark false n) (sym (dark true n)))
... | ()

-- More strongly, arbitrary long intervals on every actual path
-- omit the oldest physical cursor position (1), despite recurrence.
module Gaps (f : Nat → Bool) where
  open R.Stream f

  high : ∀ n d → suc (suc d) ≤ pos n → ∀ j → j ≤ d →
         ¬ (pos (j + n) ≡ 1)
  high n d bound zero le eq = bad (pos n) bound eq
    where
    bad : ∀ k → suc (suc d) ≤ k → k ≡ 1 → ⊥
    bad .1 (s≤s ()) refl
  high n (suc d) bound (suc j) (s≤s le) eq = high (suc n) d next j le
    (trans (cong pos (shift j n)) eq)
    where
    shift : ∀ j n → j + suc n ≡ suc (j + n)
    shift zero n = refl
    shift (suc j) n = cong suc (shift j n)
    descend : ∀ k → pos n ≡ k → suc (suc (suc d)) ≤ k → suc (suc d) ≤ pos (suc n)
    descend (suc k) witness (s≤s h) rewrite advance-one n k witness = h
    next : suc (suc d) ≤ pos (suc n)
    next = descend (pos n) refl bound

  arbitrary-gap : ∀ d → Σ Nat λ r → (suc d ≤ r) ×
                    (∀ j → j ≤ d → ¬ (pos (j + suc r) ≡ 1))
  arbitrary-gap d with sweep (pos (suc d)) 0 (suc d) refl z≤n
  ... | r , le , at-zero = r , le , high (suc r) d bound
    where
    bound : suc (suc d) ≤ pos (suc r)
    bound rewrite restart r at-zero = s≤s le

-- Keep the same underlying transition and both original prices.
-- A setting bit can be followed by ANY actual readout sequence.
-- This is an admissible marking result, not a mechanism that picks it.
both-settings : ∀ (table : Bool → Nat → Bool) b → History (prefix b (table b))
both-settings table b = independence (prefix b (table b))
