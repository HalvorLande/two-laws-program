{-# OPTIONS --safe --without-K #-}

-- Sprint 5, turn 3. What has waited for ever does not begin, and where order comes from.
--
--   been-here       in a room that has always been the same size, the state of now has been there before
--   no-late-start   ... so whatever this state sets off now, it was set off before: an eternal room never starts to grow
--   order-balance   order (what a room can hold minus what is open in it) comes only from room that grew from within
--   strangers-only  ... so a room that only strangers come into has no order
--   sealed          ... and a sealed room keeps the order it has
module Opus.S5_Order where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Agda.Builtin.List using (List; []; _∷_)
open import Opus.S2_AreaLaw using (sym; trans; cong)
open import Opus.S2_MustAnswer using (⊥; +assoc; +comm)
open import Opus.S2_FewerSentences using (Fin)
open import Opus.S5_Beginning using (Lossless; module Fixed)

-- ---------------------------------------------------------- 1. a room that has always been the same

module Eternal {n : Nat} (step : Fin n → Fin n) (ok : Lossless step)
               (ago : Nat → Fin n) (law : ∀ t → step (ago (suc t)) ≡ ago t) where

  open Fixed step ok

  private
    forward : ∀ s t → after s (ago (s + t)) ≡ ago t
    forward zero t = refl
    forward (suc s) t = trans (cong step (trans (cong (λ m → after s (ago m)) (shift s t)) (forward s (suc t)))) (law t)
      where
      shift : ∀ s t → suc s + t ≡ s + suc t
      shift zero t = refl
      shift (suc s) t = cong suc (shift s t)

    undo : ∀ s x y → after s x ≡ after s y → x ≡ y
    undo zero x y e = e
    undo (suc s) x y e = undo s x y (ok _ _ e)

    plus-zero : ∀ s → s + 0 ≡ s
    plus-zero s = +comm s 0

  been-here : Σ Nat λ d → ago (suc d) ≡ ago 0
  been-here with returns (ago 0)
  ... | d , p = d , undo (suc d) (ago (suc d)) (ago 0)
        (trans (trans (cong (λ m → after (suc d) (ago m)) (sym (plus-zero (suc d)))) (forward (suc d) 0)) p)

  -- Sets-off x: in the state x the room starts to grow. If it does so now, it did so before.
  no-late-start : (Sets-off : Fin n → Set) → (∀ t → Sets-off (ago (suc t)) → ⊥) → Sets-off (ago 0) → ⊥
  no-late-start Sets-off never now with been-here
  ... | d , p = never d (carry (sym p) now)
    where
    carry : ∀ {x y} → x ≡ y → Sets-off x → Sets-off y
    carry refl s = s

-- ---------------------------------------------------------- 2. where order comes from, in bits

data Event : Set where
  stirred  : Event          -- nothing comes in, nothing is lost
  within   : Nat → Event    -- the room grows by itself: new ways, and nothing new that is open
  stranger : Nat → Event    -- ways from elsewhere come in. Nothing at hand says anything about them, so all of them are open

record Room : Set where
  constructor room
  field
    holds open' : Nat
open Room

next-room : Event → Room → Room
next-room stirred r = r
next-room (within k) r = room (k + holds r) (open' r)
next-room (stranger k) r = room (k + holds r) (k + open' r)

history : List Event → Room → Room
history [] r = r
history (e ∷ es) r = next-room e (history es r)

grown : List Event → Nat
grown [] = 0
grown (stirred ∷ es) = grown es
grown (within k ∷ es) = k + grown es
grown (stranger k ∷ es) = grown es

private
  swap : ∀ a b c → a + (b + c) ≡ b + (a + c)
  swap a b c = trans (sym (+assoc a b c)) (trans (cong (_+ c) (+comm a b)) (+assoc b a c))

-- Every room starts with one way: it holds 0 bits, and 0 bits are open.
order-balance : ∀ es → holds (history es (room 0 0)) ≡ grown es + open' (history es (room 0 0))
order-balance [] = refl
order-balance (stirred ∷ es) = order-balance es
order-balance (within k ∷ es) = trans (cong (k +_) (order-balance es)) (sym (+assoc k (grown es) _))
order-balance (stranger k ∷ es) = trans (cong (k +_) (order-balance es)) (swap k (grown es) _)

only-strangers : List Nat → List Event
only-strangers [] = []
only-strangers (k ∷ ks) = stranger k ∷ only-strangers ks

strangers-only : ∀ ks → holds (history (only-strangers ks) (room 0 0)) ≡ open' (history (only-strangers ks) (room 0 0))
strangers-only [] = refl
strangers-only (k ∷ ks) = cong (k +_) (strangers-only ks)

sealed : ∀ order r → holds r ≡ order + open' r → holds (next-room stirred r) ≡ order + open' (next-room stirred r)
sealed order r e = e
