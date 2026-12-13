{-# OPTIONS --safe --without-K #-}

module Wall1.CovariantFirst where

open import Agda.Builtin.Sigma using (Σ; _,_; fst)
open import Agda.Builtin.Equality using (_≡_; refl)
open import LawV2.SelfContainmentGenerativity
  using (⊥; ¬_; _×_; _,_; _⊎_; inl; inr; ⊥-elim; sym)
open import Wall1.Marginal using (_⊑_; Dec)
open import Wall1.TwoRegimes using (Agenda; Survey; Cone; Proposal; module Select)
open import Wall1.RetainFrontier using (module Filter)

-- Applying the old two-position criterion at Unit would assume the
-- very distinction we want. Here a target is a property of an actual
-- newly executable test, e.g. carrying two distinguishable values.
module At {H : Agenda} (s : Survey H) (c : Cone H) (ok : Survey.Complete s)
          (clear : Agenda.Clear H) (target : Cone.Test c → Set) where
  open Cone c
  open Select s c

  Creates : X → Set
  Creates x = Σ Test (λ t → delta x t × target t)

  upward : ∀ {x y} → Better y x → Creates x → Creates y
  upward (_ , (inc , _) , _) (t , gain , goal) = t , inc t gain , goal

  -- Reuse the very same proof as RetainFrontier.Stage.
  module Finite = Filter.Finite s c ok clear Creates upward

  -- Replay of every resulting observation excludes a mere alias.
  -- To infer a carrier from this lemma requires the converse bridge.
  alias : ∀ x → after x ⊑ before → ¬ Eligible x
  alias x replay e = alias-excluded clear replay (fst (_×_.proj₁ (Eligible.prime-base e)))

  forced-if : (∀ x → ¬ Creates x → after x ⊑ before) →
              (∀ x → Dec (Creates x)) → ∀ x → Eligible x → Creates x
  forced-if collapse decide x e with decide x
  ... | inl w = w
  ... | inr no = ⊥-elim (alias x (collapse x no) e)

  -- A weaker assertion concerns the endpoint of a maximal history.
  -- Instantiate at its terminal cone, not at a conjectured first step.
  Present = Σ Test (λ t → before t × target t)

  terminal : Halt → (Present ⊎ Σ X Enough) → Present
  terminal stop (inl present) = present
  terminal stop (inr (x , sufficient)) = ⊥-elim (Halt.exhausted stop x sufficient)

  -- One permanently affordable new test at a missing terminal basis
  -- suffices, even when its own package is nonprime or dominated.
  affordable : (x : X) → Proposal.Admissible (offer x) →
               (t : Test) → after x t → ¬ before t →
               Critical (delta x) (burden x) → ¬ Halt
  affordable x legal t supplied missing pay stop =
    Halt.exhausted stop x (extend clear legal ((t , supplied , missing) , pay))

-- On the literal singleton the two old inputs can never be separated,
-- even if arbitrarily many new observations become available.
module Thin {Y T V : Set} (thin : ∀ (a b : Y) → a ≡ b)
            (read : T → Y → V) where
  stays : ∀ (h : Y → Y) y t → read t y ≡ read t (h y)
  stays h y t = LawV2.SelfContainmentGenerativity.cong (read t) (thin y (h y))
