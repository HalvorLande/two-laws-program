{-# OPTIONS --safe --without-K #-}

module Wall1.OriginOverlap where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import LawV2.SelfContainmentGenerativity using (⊥; ¬_; ⊤; tt; trans; cong; sym)
open import Wall1.OriginHandoff using (Pair; slots; module Boundary)
open Pair

-- Local changes have a footprint on the shared record. They compose
-- when the two footprints agree. Codes name the induced changes on
-- the overlap, not the programs delivering the requested answers.
module Glue {S K : Set} (Move : S → S → Set)
            (id : ∀ a → Move a a)
            (rev : ∀ {a b} → Move a b → Move b a)
            (_∙_ : ∀ {a b c} → Move a b → Move b c → Move a c)
            (restrict : ∀ {a b} → Move a b → K)
            (_⋆_ : K → K → K)
            (law : ∀ {a b c} (m : Move a b) (n : Move b c) →
                   restrict (m ∙ n) ≡ restrict m ⋆ restrict n)
            (unit : ∀ a b → restrict (id a) ≡ restrict (id b)) where

  Compatible : Pair S → Pair S → Set
  Compatible i j =
    Σ (Move (consumer i) (consumer j)) (λ m →
    Σ (Move (producer i) (producer j)) (λ n → restrict m ≡ restrict n))

  same : ∀ i → Compatible i i
  same i = id _ , id _ , unit _ _

  join : ∀ {i j k} → Compatible i j → Compatible j k → Compatible i k
  join (a , b , eq) (c , d , eq') =
    a ∙ c , b ∙ d , trans (law a c)
      (trans (cong (_⋆ restrict c) eq) (trans (cong (restrict b ⋆_) eq') (sym (law b d))))

  module P = Boundary Compatible same join

  -- Exact criterion. A change of the producer must have a matching
  -- footprint available to an automorphism of the fixed consumer.
  Match : S → S → Set
  Match a b = Σ (Move a a) (λ m → Σ (Move a b) (λ n → restrict m ≡ restrict n))

  sufficient : ∀ {a b} → Match a b → P.Required (slots a b)
  sufficient = P.fixed

  necessary : ∀ {a b} → P.Required (slots a b) → Match a b
  necessary {a} {b} must with P.exact must
  ... | z , m , n , p = join {slots a a} {slots z z} {slots a b}
    (rev m , rev m , refl) (m , n , p)

  -- When the consumer action itself must be literal identity, this
  -- one check suffices. It never quantifies over acceptance policies.
  private-change : ∀ {a b} → (n : Move a b) → restrict n ≡ restrict (id a) →
                   P.Required (slots a b)
  private-change {a} n p = sufficient (id a , n , sym p)

  literal : ∀ {a b} → (∀ (m : Move a a) → restrict m ≡ restrict (id a)) →
            P.Required (slots a b) →
            Σ (Move a b) (λ n → restrict n ≡ restrict (id a))
  literal rigid must with necessary must
  ... | m , n , p = n , trans (sym p) (rigid m)

  -- Failure of the check on one proposed n does not decide the orbit.
  -- Excluding every match gives an explicit invariant refusal policy.
  reject : ∀ {a b} → (Match a b → ⊥) →
           P.Orbit (slots a b) → ⊥
  reject no o = no (necessary (P.force o))

-- Exactly the same local changes. In one contract the change is
-- private, in the other it flips a shared convention.
module Test where
  open import Agda.Builtin.Bool using (Bool; false; true)
  open import Wall1.OriginHandoff using (module Controls)

  Move : Bool → Bool → Set
  Move _ _ = ⊤

  xor : Bool → Bool → Bool
  xor false b = b
  xor true b = Controls.flip b

  comp : ∀ a b c → xor a c ≡ xor (xor a b) (xor b c)
  comp false false c = refl
  comp false true c = sym (Controls.twice c)
  comp true false c = refl
  comp true true c = refl

  neutral : ∀ a → xor a a ≡ false
  neutral true = refl
  neutral false = refl

  module Local = Glue Move (λ _ → tt) (λ _ → tt) (λ _ _ → tt)
                 (λ _ → tt) (λ _ _ → tt) (λ _ _ → refl) (λ _ _ → refl)
  module Shared = Glue Move (λ _ → tt) (λ _ → tt) (λ _ _ → tt)
                  (λ {a} {b} _ → xor a b) xor (λ {a} {b} {c} _ _ → comp a b c)
                  (λ a b → trans (neutral a) (sym (neutral b)))

  local-must : Local.P.Required (slots false true)
  local-must = Local.private-change tt refl

  shared-reject : ¬ Shared.P.Orbit (slots false true)
  shared-reject = Shared.reject (λ { (_ , _ , ()) })
