{-# OPTIONS --safe --without-K #-}

-- Two finite steps of the operational audit. No real analysis is assumed.
module RecordGeometry.OperationalSigns where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)

data Empty : Set where

absurd : {A : Set} → Empty → A
absurd ()

infix 4 _≠_
_≠_ : {A : Set} → A → A → Set
x ≠ y = x ≡ y → Empty

data Dec (P : Set) : Set where
  yes : P → Dec P
  no  : (P → Empty) → Dec P

infixr 3 _or_
data _or_ (P Q : Set) : Set where
  left  : P → P or Q
  right : Q → P or Q

xor : Bool → Bool → Bool
xor false x = x
xor true false = true
xor true true = false

-- A local pi rotation flips any two distinct axes. A skew coordinate
-- transforms by the product of two signs, a vector by just one sign.
module Signs (Axis : Set) (eq : (x y : Axis) → Dec (x ≡ y))
             (i j k : Axis) (apart : i ≠ j) where

  flip : Axis → Axis → Axis → Bool
  flip u v x with eq x u
  ... | yes _ = true
  ... | no _ with eq x v
  ...   | yes _ = true
  ...   | no _ = false

  Same : Set
  Same = ∀ u v → u ≠ v → xor (flip u v i) (flip u v j) ≡ flip u v k

  Cover : Set
  Cover = ∀ x → (x ≡ i) or (x ≡ j) or (x ≡ k)

  reverse : ∀ {x y : Axis} → x ≡ y → y ≡ x
  reverse refl = refl

  first : ∀ u v → flip u v u ≡ true
  first u v with eq u u
  ... | yes _ = refl
  ... | no n = absurd (n refl)

  second : ∀ u v → flip u v v ≡ true
  second u v with eq v u
  ... | yes _ = refl
  ... | no _ with eq v v
  ...   | yes _ = refl
  ...   | no n = absurd (n refl)

  outside : ∀ u v x → x ≠ u → x ≠ v → flip u v x ≡ false
  outside u v x p q with eq x u
  ... | yes h with p h
  ...   | ()
  outside u v x p q | no _ with eq x v
  ... | yes h with q h
  ...   | ()
  outside u v x p q | no _ | no _ = refl

  third : Same → flip i j k ≡ false
  third h with h i j apart
  ... | p rewrite first i j | second i j = reverseBool p
    where reverseBool : ∀ {a b : Bool} → a ≡ b → b ≡ a
          reverseBool refl = refl

  conflict : ∀ {x y : Axis} → x ≡ y → flip i j x ≡ false →
             flip i j y ≡ true → Empty
  conflict refl p q rewrite p = impossible q
    where impossible : false ≡ true → Empty
          impossible ()

  distinct-i : Same → k ≠ i
  distinct-i h p = conflict p (third h) (first i j)

  distinct-j : Same → k ≠ j
  distinct-j h p = conflict p (third h) (second i j)

  no-fourth : Same → Cover
  no-fourth h x with eq x i | eq x j | eq x k
  ... | yes p | _ | _ = left p
  ... | no _ | yes q | _ = right (left q)
  ... | no _ | no _ | yes r = right (right r)
  ... | no p | no q | no r with h i x (λ e → p (reverse e))
  ...   | s rewrite first i x
                  | outside i x j (λ e → apart (reverse e)) (λ e → q (reverse e))
                  | outside i x k (distinct-i h) (λ e → r (reverse e))
                = absurd (impossible s)
    where impossible : true ≡ false → Empty
          impossible ()

-- In a square with two sharp coordinate tests the two diagonal mixtures
-- coincide. For a joint test, the ++ event would be certain at ++ and
-- impossible at each other corner. Even its support violates this equality.
module Square (hit : Bool → Bool → Set)
              (both : hit true true)
              (onlyX : ∀ x y → hit x y → x ≡ true)
              (onlyY : ∀ x y → hit x y → y ≡ true) where

  MixturesAgree : Set
  MixturesAgree = (hit true true or hit false false) →
                  (hit true false or hit false true)

  no-joint : MixturesAgree → Empty
  no-joint agree with agree (left both)
  ... | left p with onlyY true false p
  ...   | ()
  no-joint agree | right p with onlyX false true p
  ...   | ()

-- For two independently variable Bob coordinates, fix one axis in a
-- spectator coordinate. Project the correlation derivative onto it and
-- take the difference between two values of Bob's other coordinate.
-- Affinity makes that difference the same at both spectator poles.
-- The two zero-probability tests identify it with opposite signs of the
-- same marginal difference. Only the torsion-free step is needed here.
module Spectator (V : Set) (zero : V) (neg : V → V)
                 (fixed : ∀ v → v ≡ neg v → v ≡ zero) where

  no-cross : ∀ (m plus minus : V) → plus ≡ minus →
             plus ≡ m → minus ≡ neg m → m ≡ zero
  no-cross m .m .(neg m) same refl refl = fixed m same
