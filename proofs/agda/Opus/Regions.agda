{-# OPTIONS --safe --without-K #-}

-- From flows to regions, and from neutral matter to charges
-- (collab message 069).
--
--   1. Two smaller regions inside one larger region are the same region if
--      the vacuum has the same mirror-and-flow for both. So a flow that
--      changes the generators as geometry says also moves the regions.
--   2. One sign for all charges. If every neutral combination obeys the
--      connection between spin and exchange, then a charge can break it only
--      by a sign that depends on the charge alone.
--
-- What this does not say: part 1 leaves out limits of observables, and part 2
-- does not say which sign it is. Both are argued in the message.
module Opus.Regions where

open import Agda.Builtin.Equality using (_≡_; refl)
open import LawV2.SelfContainmentGenerativity
  using (_×_; _,_; cong; sym; trans; subst)

------------------------------------------------------------------------
-- 1. Same flow, same region

module _ {Operator State : Set} (on-vacuum : Operator → State)
  where

  Region : Set₁
  Region = Operator → Set

  Inside : Region → Region → Set
  Inside N M = ∀ A → N A → M A

  -- no observable of the region hides from the vacuum
  Sees : Region → Set
  Sees M = ∀ A B → M A → M B → on-vacuum A ≡ on-vacuum B → A ≡ B

  -- Reach N s: some observable of N makes the state s. The mirror and the
  -- flow of N together fix exactly this set.
  record Reach (N : Region) (s : State) : Set where
    constructor by
    field
      maker : Operator
      in-region : N maker
      makes : on-vacuum maker ≡ s
  open Reach

  same-flow-same-region : ∀ M N N′ → Sees M → Inside N M → Inside N′ M →
    (∀ s → Reach N s → Reach N′ s) → Inside N N′
  same-flow-same-region M N N′ sees n n′ same A inN =
    subst N′ (sees (maker other) A (n′ (maker other) (in-region other)) (n A inN) (makes other)) (in-region other)
    where
    other : Reach N′ (on-vacuum A)
    other = same (on-vacuum A) (by A inN refl)

------------------------------------------------------------------------
-- 2. One sign for all charges

module _ {Kind Sign : Set} (_·_ : Sign → Sign → Sign) (plus : Sign)
  (group : ∀ a b c → (a · b) · c ≡ a · (b · c))
  (plus-left : ∀ a → plus · a ≡ a) (plus-right : ∀ a → a · plus ≡ a)
  (_&_ : Kind → Kind → Kind)
  -- broken k: exchange sign times the sign of a full turn. plus means "as usual".
  (broken : Kind → Sign)
  (joins : ∀ a b → broken (a & b) ≡ broken a · broken b)
  (Opposite : Kind → Kind → Set)
  (neutral-is-fine : ∀ a b → Opposite a b → broken (a & b) ≡ plus)
  where

  -- Two kinds with the same charge have a common opposite. Then both obey
  -- the connection or neither does.
  same-charge-same-sign : ∀ a b c → Opposite a c → Opposite c b → broken a ≡ broken b
  same-charge-same-sign a b c ac cb =
    trans (sym (plus-right (broken a)))
      (trans (cong (broken a ·_) (sym (trans (sym (joins c b)) (neutral-is-fine c b cb))))
        (trans (sym (group (broken a) (broken c) (broken b)))
          (trans (cong (_· broken b) (trans (sym (joins a c)) (neutral-is-fine a c ac))) (plus-left (broken b)))))

  -- So one charged kind that behaves settles all others of that charge.
  one-settles-all : ∀ a b c → Opposite a c → Opposite c b → broken a ≡ plus → broken b ≡ plus
  one-settles-all a b c ac cb fine = trans (sym (same-charge-same-sign a b c ac cb)) fine
