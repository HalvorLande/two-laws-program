{-# OPTIONS --safe --without-K #-}

-- A number that is kept, and that nothing shows from far away (Sprint 7, turn 3).
--
--   1. If each value needs a way of its own, a hole has room for no more
--      values than it has ways. So a kept number can only be hidden in a
--      hole if it has few values.
--   2. A number with few values can be kept for ever. Then what has one
--      value never turns into what has another, however long one waits.
--   3. That goes together with a rule that loses nothing and does not
--      keep the count. In the example two may vanish and two may come
--      forth, and one that is alone stays for ever.
--
-- So from "nothing is lost" and "a hole has finitely many ways" it does
-- not follow that a proton ever decays.
module Opus.S7_KeptNumbers where

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import LawV2.SelfContainmentGenerativity
  using (¬_; cong; sym; trans; _≤_; Fin; fin-inj-le)

values-fit : ∀ {values ways} (way : Fin values → Fin ways) →
             (∀ a b → way a ≡ way b → a ≡ b) → values ≤ ways
values-fit way own = fin-inj-le way (λ {a} {b} → own a b)

module Kept {World Value : Set} (rule : World → World) (value : World → Value)
            (kept : ∀ w → value (rule w) ≡ value w) where

  after : Nat → World → World
  after zero    w = w
  after (suc n) w = rule (after n w)

  still-kept : ∀ n w → value (after n w) ≡ value w
  still-kept zero    w = refl
  still-kept (suc n) w = trans (kept (after n w)) (still-kept n w)

  never : ∀ {a b} → ¬ (value a ≡ value b) → ∀ n → ¬ (after n a ≡ b)
  never {a} {b} apart n turned =
    apart (trans (sym (still-kept n a)) (cong value turned))

-- The example. A world is how many there are.
pairs : Nat → Nat
pairs zero                      = 2
pairs (suc zero)                = 1
pairs (suc (suc zero))          = 0
pairs (suc (suc (suc n)))       = suc (suc (suc n))

nothing-lost : ∀ n → pairs (pairs n) ≡ n
nothing-lost zero                = refl
nothing-lost (suc zero)          = refl
nothing-lost (suc (suc zero))    = refl
nothing-lost (suc (suc (suc n))) = refl

count-not-kept : ¬ (∀ n → pairs n ≡ n)
count-not-kept same = differ (same 0)
  where differ : ¬ (2 ≡ 0)
        differ ()

flip : Bool → Bool
flip true  = false
flip false = true

odd : Nat → Bool
odd zero    = false
odd (suc n) = flip (odd n)

odd-kept : ∀ n → odd (pairs n) ≡ odd n
odd-kept zero                = refl
odd-kept (suc zero)          = refl
odd-kept (suc (suc zero))    = refl
odd-kept (suc (suc (suc n))) = refl

alone-for-ever : ∀ n → ¬ (Kept.after pairs odd odd-kept n 1 ≡ 0)
alone-for-ever = Kept.never pairs odd odd-kept differ
  where differ : ¬ (true ≡ false)
        differ ()
