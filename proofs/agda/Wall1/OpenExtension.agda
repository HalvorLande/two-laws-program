{-# OPTIONS --safe --without-K #-}

module Wall1.OpenExtension where

-- This concerns a new PUBLIC transaction in the experimental open
-- branch. A local invocation of an installed operation pays no such bar.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import LawV2.SelfContainmentGenerativity
  using (⊥; tt; ¬_; _×_; _,_; _⊎_; inl; inr; subst; _≤_)
open import Wall1.Marginal using (_⊑_; Dominates; never-self)
open import Wall1.TwoRegimes using (Agenda; Survey; Cone; Proposal; module Select)

-- At any residual basis, a service still exclusive to the proposed
-- atom protects it against both marginal loss and third-party rivals,
-- if this service alone pays its cost. No numerical ranking of the
-- other offers is necessary. The service may have many derivations.
module Protect {H : Agenda} (s : Survey H) (c : Cone H)
               (audited : Survey.Complete s) (clear : Agenda.Clear H)
               (x : Cone.X c) where
  open Cone c
  open Select s c

  Atom : Set
  Atom = (y : X) → ¬ Part y x

  module One (q : Test)
             (missing : ¬ before q) (added : after x q)
             (exclusive : (y : X) → burden y ≤ burden x → after y q →
                          (y ≡ x) ⊎ Part x y)
             (suffices : Critical (λ t → t ≡ q) (burden x))
             (monotone : ∀ U V → U ⊑ V → Critical U (burden x) → Critical V (burden x))
             (atomic : Atom) (legal : Proposal.Admissible (offer x)) where
    gained : delta x q
    gained = added , missing

    positive : Enough x
    positive = extend clear legal ((q , gained) ,
      monotone _ _ (λ { .q refl → gained }) suffices)

    direct : PrimeBase x
    direct = (positive , tt) , (λ y p _ → atomic y p)

    unbeatable : (y : X) → PrimeBase y → ¬ Better y x
    unbeatable y (base , prime) (_ , ((cover , cost) , strict))
      = decide (exclusive y cost (_×_.proj₁ (cover q gained)))
      where
      decide : (y ≡ x) ⊎ Part x y → ⊥
      decide (inl eq) = never-self (delta x) (burden x)
        (subst (λ z → Dominates (delta z) (delta x) (burden z) (burden x)) eq
               ((cover , cost) , strict))
      decide (inr p) = prime x p positive

    remains : Eligible x
    remains = admit audited direct unbeatable
