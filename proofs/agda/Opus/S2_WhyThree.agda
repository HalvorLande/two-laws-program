{-# OPTIONS --safe --without-K #-}

-- Sprint 2, turn 15. The steps of "why three dimensions" that are pure logic.
--
--   three           the number of independent turns, d (d - 1) / 2, is three only for d = 3
--   no-sign         a rule that gives each turn a sign or phase, and respects products,
--                   gives nothing to turns of the form a b a⁻¹ b⁻¹. In four and more
--                   dimensions all turns about a direction are made of such turns
--   same-both-ways  if only one state is left alone by all turns about a direction, the
--                   state facing the opposite way is the same state
module Opus.S2_WhyThree where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Opus.S2_AreaLaw using (sym; trans; cong; cong₂)
open import Opus.S2_MustAnswer using (⊥; pred)

-- ------------------------------------------------------------------ counting

turns : Nat → Nat
turns zero = 0
turns (suc d) = d + turns d

positive : ∀ a b → a + suc b ≡ 0 → ⊥
positive zero b ()
positive (suc a) b ()

absurd : {A : Set} → ⊥ → A
absurd ()

three : ∀ d → turns d ≡ 3 → d ≡ 3
three zero ()
three (suc zero) ()
three (suc (suc zero)) ()
three (suc (suc (suc zero))) p = refl
three (suc (suc (suc (suc d)))) p = absurd (positive d _ (cong (λ n → pred (pred (pred n))) p))

-- -------------------------------------------------------------------- groups

record Group : Set₁ where
  infixl 7 _·_
  field
    G : Set
    _·_ : G → G → G
    e : G
    _⁻¹ : G → G
    assoc : ∀ a b c → (a · b) · c ≡ a · (b · c)
    left : ∀ a → e · a ≡ a
    inverse : ∀ a → a ⁻¹ · a ≡ e
    inverse′ : ∀ a → a · a ⁻¹ ≡ e

module _ (T : Group) where
  open Group T

  -- Signs and phases: they can be multiplied in any order.
  record Phases : Set₁ where
    field
      F : Set
      _∙_ : F → F → F
      one : F
      assoc′ : ∀ a b c → (a ∙ b) ∙ c ≡ a ∙ (b ∙ c)
      comm : ∀ a b → a ∙ b ≡ b ∙ a
      left′ : ∀ a → one ∙ a ≡ a
      phase : G → F
      products : ∀ a b → phase (a · b) ≡ phase a ∙ phase b
      nothing : phase e ≡ one

  module _ (P : Phases) where
    open Phases P

    no-sign : ∀ a b → phase ((a · b) · (a ⁻¹ · b ⁻¹)) ≡ one
    no-sign a b =
      trans (products (a · b) (a ⁻¹ · b ⁻¹))
        (trans (cong₂ _∙_ (products a b) (products (a ⁻¹) (b ⁻¹)))
          (trans (cong (_∙ (phase (a ⁻¹) ∙ phase (b ⁻¹))) (comm (phase a) (phase b)))
            (trans (assoc′ (phase b) (phase a) _)
              (trans (cong (phase b ∙_) (trans (sym (assoc′ (phase a) (phase (a ⁻¹)) (phase (b ⁻¹))))
                  (trans (cong (_∙ phase (b ⁻¹)) (cancels a)) (left′ _))))
                (cancels b)))))
      where
      cancels : ∀ c → phase c ∙ phase (c ⁻¹) ≡ one
      cancels c = trans (sym (products c (c ⁻¹))) (trans (cong phase (inverse′ c)) nothing)

  -- A thing: states (up to a phase), and what turns do to them.
  record Thing : Set₁ where
    field
      State : Set
      turn : G → State → State
      in-turn : ∀ a b s → turn (a · b) s ≡ turn a (turn b s)
      About : G → Set                       -- turns about one direction
      state : State
      still : ∀ h → About h → turn h state ≡ state
      only : ∀ s → (∀ h → About h → turn h s ≡ s) → s ≡ state

  module _ (X : Thing) where
    open Thing X

    -- flip turns the direction round. Seen from there, turns about the direction
    -- are still turns about the direction.
    same-both-ways : ∀ flip → (∀ h → About h → About (flip ⁻¹ · h · flip)) → turn flip state ≡ state
    same-both-ways r keeps = only (turn r state) λ h about →
      trans (sym (in-turn h r state))
        (trans (cong (λ g → turn g state) (around h))
          (trans (in-turn r (r ⁻¹ · h · r) state) (cong (turn r) (still _ (keeps h about)))))
      where
      around : ∀ h → h · r ≡ r · (r ⁻¹ · h · r)
      around h = sym (trans (sym (assoc r (r ⁻¹ · h) r))
        (cong (_· r) (trans (sym (assoc r (r ⁻¹) h)) (trans (cong (_· h) (inverse′ r)) (left h)))))
