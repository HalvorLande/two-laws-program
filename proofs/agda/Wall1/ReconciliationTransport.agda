{-# OPTIONS --safe --cubical --guardedness #-}

module Wall1.ReconciliationTransport where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Bool using (Bool; false; true)
open import Cubical.Data.Empty using (⊥)
import Agda.Builtin.Equality as I
open import Wall1.ComparisonData using (Data; Empty)

import Wall1.PublicTransport as Public

path : ∀ {X : Type₀} {x y : X} → x I.≡ y → x ≡ y
path I.refl = refl

exact : ∀ {X : Type₀} {x y : X} → x ≡ y → x I.≡ y
exact {x = x} p = subst (x I.≡_) p I.refl

absurd : Empty → ⊥
absurd ()

-- The entire vocabulary of operations M can stay available in one
-- family, without committing either owner to a new comparison outcome.
module Realize {X Y M : Type₀} {x : X} {y : Y} (d : Data X Y M x y) where
  open Data d
  src dst : M → Bool
  src _ = false
  dst _ = true

  slots : Bool → Type₀
  slots false = X
  slots true = Y

  link : M → X ≃ Y
  link m = isoToEquiv (iso (send m) (back m) (λ v → path (right m v)) (λ u → path (left m u)))

  module S = Public.Snapshot src dst slots link false
  open S.G using (Walk; forward; start)
  open S.L using (Realization)
  open S.L.Realization

  example : Realization
  example = S.L.free

  p q : Walk false true
  p = forward meet start
  q = forward apart start

  separate : S.send p x ≡ S.send q x → ⊥
  separate h = absurd (miss (exact (sym h ∙ path hit)))

  distinct : (R : Realization) → edge R meet ≡ edge R apart → ⊥
  distinct R h = S.L.Trace.Compare.distinguish false R p q x separate
                    (cong (λ z → refl ∙ z) h)

  no-set : (R : Realization) → isSet (B R) → ⊥
  no-set R h = distinct R (h _ _ _ _)

  moving : S.Moving
  moving = x , S.close p q , λ h → separate
    (sym (S.cancel p q x) ∙ cong (S.send q) h)

  module Client (R : Realization) = S.Realize R moving
