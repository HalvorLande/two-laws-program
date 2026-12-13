{-# OPTIONS --safe --cubical --guardedness #-}

module Wall1.Components where

-- Regrouping a finite disjoint union. The public calculus can represent
-- totals, empty and unit. The index of an INPUT decomposition may be
-- external, as long as its equality is decidable and its cases are usable.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; invEquiv)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Relation.Nullary.Base using (Dec; yes; no)
open import Cubical.Data.Empty as E using (⊥)
open import Cubical.Data.Unit using (Unit; tt)
open import Wall1.SubstitutionObjects using (module Public)

module Rebuild (Code : Type₁) (El : Code → Type₀) where
  open Public Code El

  Total : Type₁
  Total = {X : Type₀} → Rep X → (Y : X → Type₀) →
          ((x : X) → Rep (Y x)) → Rep (Σ X Y)

  module _ (sum : Total) (one : Rep Unit) (empty : Rep ⊥) where
    small : {A : Type₀} → isProp A → Dec A → Rep A
    small h (yes a) = repackage
      (isoToEquiv (iso (λ _ → a) (λ _ → tt) (h a) (λ _ → refl))) one
    small h (no n) = repackage
      (isoToEquiv (iso E.rec n (λ a → E.rec (n a)) (λ ()))) empty

    module Union {I₀ : Type₀} (h : isSet I₀)
                 (dec : (i j : I₀) → Dec (i ≡ j))
                 (X : I₀ → Type₀) (whole : Rep (Σ I₀ X)) where
      component : (i : I₀) → Rep (X i)
      component i = repackage (invEquiv (isoToEquiv (iso incl read right left)))
        (sum whole (λ w → i ≡ fst w) (λ w → small (h i (fst w)) (dec i (fst w))))
        where
          Fiber = Σ[ w ∈ Σ I₀ X ] i ≡ fst w
          incl : X i → Fiber
          incl x = (i , x) , refl
          read : Fiber → X i
          read ((j , x) , p) = subst X (sym p) x
          right : (w : Fiber) → incl (read w) ≡ w
          right ((j , x) , p) =
            J (λ j p → (y : X j) → incl (read ((j , y) , p)) ≡ ((j , y) , p))
              (λ y → cong incl (substRefl {B = X} {x = i} y)) p x
          left : (x : X i) → read (incl x) ≡ x
          left x = substRefl {B = X} {x = i} x

      arrange : {J₀ : Type₀} → Rep J₀ → (which : J₀ → I₀) →
                Rep (Σ J₀ (λ j → X (which j)))
      arrange keys which = sum keys _ (λ j → component (which j))
