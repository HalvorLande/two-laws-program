{-# OPTIONS --safe --without-K #-}

module Wall1.SeparatedContexts where

-- Constructive amalgamation of substitutions on the actual raw syntax.
-- The right block is fresh over V. The left map i can replace variables
-- by arbitrary terms. In particular, i = weaken m gives two fresh blocks.
--
--       V  --------- i ---------> W
--       |                         |
--   weaken n                  weaken n
--       |                         |
--       v                         v
--   LiftN n V ---- liftN-sub n i ---> LiftN n W
--
-- A cocone with values in Z is a pair σ, τ of substitutions agreeing
-- on V. We construct its mediator, uniquely up to pointwise equality.
-- This is a statement about substitution, not a rule for admitting an
-- act, certifying typing, or executing a new public command.

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import LawV2.GenericSubstitutionNaturality
open import Wall1.SealedSubstitution using (weaken; grammar-cong; discharge-cong)

private
  variable V W Z D : Set

infixl 5 _▹_

_▹_ : Sub W Z → KTm Z → Sub (Lift W) Z
(σ ▹ t) bound = t
(σ ▹ t) (free x) = σ x

-- Restricting after a change of base agrees with first restricting.
prefix : (n : Nat) (ρ : Sub (LiftN n W) Z) (i : Sub V W) →
         ((ρ ∘s liftN-sub n i) ∘s weaken n) ≗ ((ρ ∘s weaken n) ∘s i)
prefix zero ρ i x = refl
prefix (suc n) ρ i x =
  trans (prefix n ρ (lift-sub i) (free x))
        (subst-rename-fusion (ρ ∘s weaken n) free (i x))

square : (n : Nat) (i : Sub V W) →
         (liftN-sub n i ∘s weaken n) ≗ (weaken n ∘s i)
square n i x =
  trans (sym (subst-cong (sub-id-left (liftN-sub n i)) (weaken n x)))
    (trans (prefix n id-sub i x) (subst-cong (sub-id-left (weaken n)) (i x)))

-- At each step copy the next private image, leaving the old images
-- untouched. No equality decision or choice of a fresh global is needed.
paste : (n : Nat) (i : Sub V W) → Sub W Z → Sub (LiftN n V) Z → Sub (LiftN n W) Z
paste zero i σ τ = σ
paste (suc n) i σ τ = paste n (lift-sub i) (σ ▹ (τ ∘s weaken n) bound) τ

left : (n : Nat) (i : Sub V W) (σ : Sub W Z) (τ : Sub (LiftN n V) Z) →
       (paste n i σ τ ∘s weaken n) ≗ σ
left zero i σ τ x = refl
left (suc n) i σ τ x = left n (lift-sub i) (σ ▹ (τ ∘s weaken n) bound) τ (free x)

right : (n : Nat) (i : Sub V W) (σ : Sub W Z) (τ : Sub (LiftN n V) Z) →
        (σ ∘s i) ≗ (τ ∘s weaken n) → (paste n i σ τ ∘s liftN-sub n i) ≗ τ
right zero i σ τ agree = agree
right (suc n) i σ τ agree = right n (lift-sub i) next τ step
  where
  next = σ ▹ (τ ∘s weaken n) bound
  step : (next ∘s lift-sub i) ≗ (τ ∘s weaken n)
  step bound = refl
  step (free x) = trans (subst-rename-fusion next free (i x)) (agree x)

-- Agreement is necessary, even if i identifies or substitutes old names.
necessary : (n : Nat) (i : Sub V W) (σ : Sub W Z) (τ : Sub (LiftN n V) Z)
            (ρ : Sub (LiftN n W) Z) →
            (ρ ∘s weaken n) ≗ σ → (ρ ∘s liftN-sub n i) ≗ τ →
            (σ ∘s i) ≗ (τ ∘s weaken n)
necessary n i σ τ ρ a b x =
  trans (sym (subst-cong a (i x)))
    (trans (sym (prefix n ρ i x)) (subst-cong b (weaken n x)))

unique : (n : Nat) (i : Sub V W) (σ : Sub W Z) (τ : Sub (LiftN n V) Z)
         (ρ : Sub (LiftN n W) Z) →
         (ρ ∘s weaken n) ≗ σ → (ρ ∘s liftN-sub n i) ≗ τ →
         ρ ≗ paste n i σ τ
unique zero i σ τ ρ a b = a
unique (suc n) i σ τ ρ a b = unique n (lift-sub i) next τ ρ step b
  where
  next = σ ▹ (τ ∘s weaken n) bound
  step : (ρ ∘s weaken n) ≗ next
  step bound = trans (sym (prefix n ρ (lift-sub i) bound)) (subst-cong b (weaken n bound))
  step (free x) = a x

-- A local check sees the instantiated grammar and linked discharge.
-- Its evidence may be proof-relevant. This parameter can express a
-- typing or validation judgement only if it factors through these data.
record Check (V Z : Set) : Set₁ where
  constructor check
  field
    api : SealedPublicGrammar V
    witness : Discharge V
    accepts : SealedPublicGrammar Z → Discharge Z → Set

  holds : Sub V Z → Set
  holds σ = accepts (reindex-grammar σ api) (reindex-discharge σ witness)

open Check using (holds)

pull : Sub V W → Check V Z → Check W Z
pull i (check G d P) = check (reindex-grammar i G) (reindex-discharge i d) P

module Restriction {V W Z : Set} (j : Sub V W) (ρ : Sub W Z) (σ : Sub V Z)
                   (law : (ρ ∘s j) ≗ σ) where
  term : (t : KTm V) → subst ρ (subst j t) ≡ subst σ t
  term t = trans (subst-comp ρ j t) (subst-cong law t)

  grammar : (G : SealedPublicGrammar V) →
            reindex-grammar ρ (reindex-grammar j G) ≡ reindex-grammar σ G
  grammar G = trans (functor-grammar-comp ρ j G) (grammar-cong law G)

  discharge : (d : Discharge V) →
              reindex-discharge ρ (reindex-discharge j d) ≡ reindex-discharge σ d
  discharge d = trans (functor-discharge-comp ρ j d) (discharge-cong law d)

  preserve : (c : Check V Z) → holds c σ → holds (pull j c) ρ
  preserve (check G d P) = back (grammar G) (discharge d)
    where
    back : ∀ {g g′ e e′} → g ≡ g′ → e ≡ e′ → P g′ e′ → P g e
    back refl refl p = p

module Together {V W Z : Set} (n : Nat) (i : Sub V W)
                (σ : Sub W Z) (τ : Sub (LiftN n V) Z)
                (agree : (σ ∘s i) ≗ (τ ∘s weaken n)) where
  joint : Sub (LiftN n W) Z
  joint = paste n i σ τ

  module L = Restriction (weaken n) joint σ (left n i σ τ)
  module R = Restriction (liftN-sub n i) joint τ (right n i σ τ agree)
  module Base = Restriction (weaken n ∘s i) joint (σ ∘s i)
    (λ x → trans (sym (sub-assoc joint (weaken n) i x)) (subst-cong (left n i σ τ) (i x)))

  -- Both local certificates survive in the very same substitution.
  both : (c : Check W Z) (d : Check (LiftN n V) Z) →
         holds c σ → holds d τ →
         Σ (holds (pull (weaken n) c) joint) (λ _ → holds (pull (liftN-sub n i) d) joint)
  both c d a b = L.preserve c a , R.preserve d b

  -- Pasting is natural under every subsequent substitution of outputs.
  later-agree : (υ : Sub Z D) → ((υ ∘s σ) ∘s i) ≗ ((υ ∘s τ) ∘s weaken n)
  later-agree υ x = trans (sub-assoc υ σ i x)
    (trans (cong (subst υ) (agree x)) (sym (sub-assoc υ τ (weaken n) x)))

  later : (υ : Sub Z D) → (υ ∘s joint) ≗ paste n i (υ ∘s σ) (υ ∘s τ)
  later υ = unique n i (υ ∘s σ) (υ ∘s τ) (υ ∘s joint)
    (λ x → trans (sub-assoc υ joint (weaken n) x) (cong (subst υ) (left n i σ τ x)))
    (λ x → trans (sub-assoc υ joint (liftN-sub n i) x) (cong (subst υ) (right n i σ τ agree x)))

-- Fresh variables on both sides of the old public context.
module Blocks {V Z : Set} (m n : Nat)
              (σ : Sub (LiftN m V) Z) (τ : Sub (LiftN n V) Z)
              (agree : (σ ∘s weaken m) ≗ (τ ∘s weaken n)) =
  Together n (weaken m) σ τ agree

-- Control. Fix the old family P and seed b of the unit computation.
-- Copy them under two new binders in the output. The private images
-- name distinct output variables, so each side can be extended to pass
-- a mixed equality test in isolation. No simultaneous lift can pass it.
-- The test compares raw syntax, with no claim about kernel conversion.
module Control (head : Nat) where
  module Rule = Wall1.SealedSubstitution.UnitRule head

  B = Fin 2
  T = Lift (Lift B)
  σ τ : Sub (Lift B) T
  σ = weaken 2 ▹ k-var bound
  τ = weaken 2 ▹ k-var (free bound)

  module Pair = Blocks 1 1 σ τ (λ _ → refl)
  module First = Blocks 1 1 σ σ (λ _ → refl)
  module Second = Blocks 1 1 τ τ (λ _ → refl)

  old-rule : reindex-discharge Pair.joint (reindex-discharge (weaken 2) Rule.original)
             ≡ reindex-discharge (weaken 2) Rule.original
  old-rule = Pair.Base.discharge Rule.original

  Mixed : Sub T T → Set
  Mixed ρ = ρ (free bound) ≡ ρ bound

  first-alone : Mixed First.joint
  first-alone = refl

  second-alone : Mixed Second.joint
  second-alone = refl

  data Empty : Set where
  impossible : k-var {T} bound ≡ k-var (free bound) → Empty
  impossible ()

  blocked : (ρ : Sub T T) → (ρ ∘s weaken 1) ≗ σ →
            (ρ ∘s liftN-sub 1 (weaken 1)) ≗ τ → Mixed ρ → Empty
  blocked ρ a b eq = impossible (trans (sym (a bound)) (trans eq (b bound)))
