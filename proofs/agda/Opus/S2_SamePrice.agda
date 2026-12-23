{-# OPTIONS --safe --without-K #-}

-- Sprint 2, turn 23. The same price everywhere, and why area must answer.
--
--   same-price     if the price of a cell depends only on what touches it, and nothing
--                  touches the cells of a cut, the cut costs (number of cells) x (one price)
--   area-answers   if visible matter and unseen ways together always make up the same
--                  room, and the ways cost the same per cell, then two states of matter
--                  with different costs have cuts of different size
module Opus.S2_SamePrice where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Opus.S2_AreaLaw using (sym; trans; cong; cong₂)
open import Opus.S2_MustAnswer using (⊥; pred; +comm)
open import Opus.S2_FewerSentences using (Fin; first; next; sum)

module _ {Touch : Set} (empty : Touch) (price : Touch → Nat) where

  same-price : ∀ n (at : Fin n → Touch) → (∀ i → at i ≡ empty) → sum n (λ i → price (at i)) ≡ n * price empty
  same-price zero at none = refl
  same-price (suc n) at none = cong₂ _+_ (cong price (none first)) (same-price n (λ i → at (next i)) (λ i → none (next i)))

cancel : ∀ a {b c} → a + b ≡ a + c → b ≡ c
cancel zero e = e
cancel (suc a) e = cancel a (cong pred e)

area-answers : {Matter : Set} (room η : Nat) (ways cost area : Matter → Nat) →
  (∀ m → ways m + cost m ≡ room) →             -- nothing is preferred: ways and cost make up the room
  (∀ m → ways m ≡ area m * η) →                -- the same price in every state
  ∀ m n → (cost m ≡ cost n → ⊥) → area m ≡ area n → ⊥
area-answers room η ways cost area full same m n differ fixed = differ (cancel (ways m) (trans (full m) (trans (sym (full n)) (cong (_+ cost n) (sym equal)))))
  where
  equal : ways m ≡ ways n
  equal = trans (same m) (trans (cong (_* η) fixed) (sym (same n)))
