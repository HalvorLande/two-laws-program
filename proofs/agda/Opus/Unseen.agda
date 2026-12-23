{-# OPTIONS --safe --without-K #-}

-- A difference that a box can never settle (message 051).
--
-- A box with N states settles at most log2 N choices (SealedBox). Suppose
-- something is hidden in one of N places, and every settled choice may be
-- used to look into one place. Then for every way of looking there is a
-- place that is never looked at. So whether something is hidden there can
-- never become a settled fact inside this box.
--
-- Use in message 051: near a black hole the two sides of a cut fail to be
-- independent by an overlap of about 1 in N. This is the counting part of
-- the argument that no finite viewpoint can see it by collecting records.
--
-- What this does not cover: a quantum computation that gets by without
-- records in between. There one needs a bound on time instead.
module Opus.Unseen where

open import Agda.Builtin.Bool using (Bool; true)
open import Agda.Builtin.Nat using (Nat; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.SelfContainmentGenerativity
  using (⊥; ⊥-elim; ¬_; _⊎_; inl; inr; sym; trans; _≤_; s≤s; ≤-trans; _<_; Fin; fzero; fsuc; fin-inj-le)
open import Opus.OpenEnded using (pow; below-pow; Choices)
open import Opus.SealedBox using (module Box)
import Wall1.DiscreteGrowth as D

private
  irreflexive : ∀ {n} → ¬ (suc n ≤ n)
  irreflexive (s≤s p) = irreflexive p

  -- Either some look finds the place, or none does.
  search : ∀ {N} k (look : Fin k → Fin N) (place : Fin N) →
           (Σ (Fin k) λ i → look i ≡ place) ⊎ (∀ i → ¬ (look i ≡ place))
  search 0 look place = inr λ ()
  search (suc k) look place with D.fin-eq (look fzero) place | search k (λ i → look (fsuc i)) place
  ... | inl hit | _ = inl (fzero , hit)
  ... | inr _ | inl (i , hit) = inl (fsuc i , hit)
  ... | inr no | inr none = inr λ { fzero → no ; (fsuc i) → none i }

  -- Go through the places one by one: all found, or one that is not.
  all-or-one : ∀ {N k} (look : Fin k → Fin N) n (place : Fin n → Fin N) →
               (∀ j → Σ (Fin k) λ i → look i ≡ place j) ⊎ (Σ (Fin n) λ j → ∀ i → ¬ (look i ≡ place j))
  all-or-one look 0 place = inl λ ()
  all-or-one {k = k} look (suc n) place with search k look (place fzero) | all-or-one look n (λ j → place (fsuc j))
  ... | inr none | _ = inr (fzero , none)
  ... | inl _ | inr (j , none) = inr (fsuc j , none)
  ... | inl hit | inl hits = inl λ { fzero → hit ; (fsuc j) → hits j }

-- Fewer looks than places: some place is never looked at.
some-place-unseen : ∀ {N k} → k < N → (look : Fin k → Fin N) → Σ (Fin N) λ place → ∀ i → ¬ (look i ≡ place)
some-place-unseen {N} {k} few look with all-or-one look N (λ j → j)
... | inr found = found
... | inl hits = ⊥-elim (irreflexive (≤-trans few (fin-inj-le (λ j → fst (hits j)) same)))
  where
  same : ∀ {i j} → fst (hits i) ≡ fst (hits j) → i ≡ j
  same {i} {j} e with hits i | hits j
  same {i} {j} refl | a , p | .a , q = trans (sym p) q

module _ {State : Set} (start : State) (step : Nat → Bool → State → State) (Open : Nat → Bool) where
  open Box start step Open

  -- In a box with N states, whatever its dynamics and however long it runs,
  -- one look per settled choice always leaves a place unseen.
  never-settled : ∀ {N} (label : State → Fin N) → (∀ s t → label s ≡ label t → s ≡ t) → Settled →
                  ∀ T (look : Fin (made T) → Fin N) → Σ (Fin N) λ place → ∀ i → ¬ (look i ≡ place)
  never-settled label tells settled T look =
    some-place-unseen (≤-trans (below-pow (made T)) (few-choices label tells settled T)) look
