{-# OPTIONS --safe --without-K --cubical-compatible #-}

module Wall1.ComparisonData where

-- Small shared signature. The source of operations can be checked in
-- ordinary Agda and transport of this data studied in Cubical Agda.
open import Agda.Builtin.Equality using (_≡_; refl)

data Empty : Set where

record Data (X Y M : Set) (x : X) (y : Y) : Set where
  field
    send : M → X → Y
    back : M → Y → X
    right : (m : M) (v : Y) → send m (back m v) ≡ v
    left : (m : M) (u : X) → back m (send m u) ≡ u
    meet apart : M
    hit : send meet x ≡ y
    miss : send apart x ≡ y → Empty
