{-# OPTIONS --safe --cubical --guardedness #-}

module Wall1.PaymentCode where

-- Connect the two investigations. The substitution premise plus codes
-- for paths and the empty type suffice to POSE the fixed-jet question
-- at the original object level, even for an impossible instance.
open import Cubical.Foundations.Prelude hiding (empty)
open import Cubical.Foundations.Equiv
  using (_≃_; invEquiv; isEquiv; isEquiv≃isEquiv'; fiber; idEquiv)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Data.Unit.Base using (Unit)
open import Wall1.SubstitutionObjects using (module Public; module Full)
open import Wall1.Connection using (Problem; Connection; twist; collapsed-impossible)
open import Wall1.FixedJet using (Jet; collapse)

module Coding (Code : Type₁) (El : Code → Type₀) where
  open Public Code El using (Rep; Closure; derive; module Both; repackage)

  record Resources : Type₁ where
    field
      one : Rep Unit
      empty : Rep ⊥
      paths : {X : Type₀} → Rep X → (x y : X) → Rep (x ≡ y)
      close : Closure

  module Compile (lib : Resources) where
    open Resources lib
    open Both (derive one close) using (total; sections)

    contractible : {X : Type₀} → Rep X → Rep (isContr X)
    contractible r = total r _ (λ x → sections r _ (paths r x))

    equivalences : {X Y : Type₀} → Rep X → Rep Y → Rep (X ≃ Y)
    equivalences {X} {Y} a b =
      total (sections a (λ _ → Y) (λ _ → b)) isEquiv λ f →
        repackage (invEquiv (isEquiv≃isEquiv' f))
          (sections b (λ y → isContr (fiber f y)) λ y →
            contractible (total a (λ x → f x ≡ y) (λ x → paths b (f x) y)))

    module At (q : Problem) (base : Rep (Problem.B q))
              (jet : Rep (Jet.F (Problem.T q) (Problem.B q)))
              (fib : (x : Problem.B q) → Rep (Problem.P q x)) where
      open Problem q
      open Connection using (move; unit; hol)
      f = Jet.η T B

      Move : Type₀
      Move = (s t : B) → f s ≡ f t → P s ≃ P t

      Normal : Move → Type₀
      Normal m = (s : B) (u : P s) → fst (m s s refl) u ≡ u

      movement : Rep Move
      movement = sections base _ λ s → sections base _ λ t →
        sections (paths jet (f s) (f t)) (λ _ → P s ≃ P t)
          (λ _ → equivalences (fib s) (fib t))

      normalization : (m : Move) → Rep (Normal m)
      normalization m = sections base _ λ s → sections (fib s) _ λ u →
        paths (fib s) (fst (m s s refl) u) u

      connection : Rep Ext
      connection = repackage
        (isoToEquiv (iso (λ w → record { move = fst w ; unit = snd w })
                         (λ k → move k , unit k) (λ _ → refl) (λ _ → refl)))
        (total movement Normal normalization)

      Moved : Ext → Type₀
      Moved k = hol k x (cong f ℓ) v ≡ v → ⊥

      payment : Rep Payment
      payment = repackage
        (isoToEquiv (iso (λ w → pay (fst w) (snd w))
                         (λ w → Payment.connection w , Payment.nontrivial w)
                         (λ _ → refl) (λ _ → refl)))
        (total connection Moved λ k →
          sections (paths (fib x) (hol k x (cong f ℓ) v) v) (λ _ → ⊥) (λ _ → empty))

-- An actual code with no inhabitant in the full interpretation.
module Control where
  open Coding Type₀ (λ X → X)
  lib : Resources
  lib = record
    { one = Unit , idEquiv _
    ; empty = ⊥ , idEquiv _
    ; paths = λ _ x y → (x ≡ y) , idEquiv _
    ; close = Full.close
    }
  open Compile.At lib (twist collapse) (_ , idEquiv _) (_ , idEquiv _) (λ _ → _ , idEquiv _)
  uninhabited : fst payment → ⊥
  uninhabited w = collapsed-impossible (fst (snd payment) w)
