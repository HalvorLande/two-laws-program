{-# OPTIONS --safe --without-K #-}

-- Vertexwise exact source test for a kick followed by a drift.
-- The link impulse j includes its sign and time increment (-h J).
module RecordGeometry.GaussStep where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)

data Empty : Set where

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

chain : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
chain refl q = q

mapEq : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
mapEq f refl = refl

-- One vertex at a time. A plaquette contributes the same oriented
-- intensity once entering and once leaving, or zero on both sides.
module Vertex (Link Q Face : Set)
              (_⊞_ : Link → Link → Link)
              (_+_ : Q → Q → Q) (neg : Q → Q) (zero : Q)
              (neutral : ∀ a → a + zero ≡ a)
              (inverse : ∀ a → a + neg a ≡ zero)
              (cancel : ∀ a {b c} → a + b ≡ a + c → b ≡ c)
              (D : Link → Q)
              (add : ∀ a b → D (a ⊞ b) ≡ D a + D b)
              (curl : Face → Link) (atVertex : Face → Q)
              (incident : ∀ f → D (curl f) ≡ atVertex f + neg (atVertex f)) where

  sweep : Link → List Face → Link
  sweep e [] = e
  sweep e (f ∷ fs) = sweep (e ⊞ curl f) fs

  boundary : ∀ e fs → D (sweep e fs) ≡ D e
  boundary e [] = refl
  boundary e (f ∷ fs) =
    chain (boundary (e ⊞ curl f) fs)
      (chain (add e (curl f))
        (chain (mapEq (λ t → D e + t) (chain (incident f) (inverse (atVertex f))))
               (neutral (D e))))

  kick : Link → List Face → Link → Link
  kick e fs j = sweep e fs ⊞ j

  update : ∀ e fs j → D (kick e fs j) ≡ D e + D j
  update e fs j = chain (add (sweep e fs) j)
    (mapEq (λ t → t + D j) (boundary e fs))

  Balance : Q → Q → Link → Set
  Balance old new j = old + D j ≡ new

  propagate : ∀ e fs j old new → D e ≡ old → Balance old new j →
              D (kick e fs j) ≡ new
  propagate e fs j old new initial law =
    chain (update e fs j) (chain (mapEq (λ t → t + D j) initial) law)

  necessary : ∀ e fs j old new → D e ≡ old → D (kick e fs j) ≡ new →
              Balance old new j
  necessary e fs j old new initial final =
    chain (mapEq (λ t → t + D j) (sym initial)) (chain (sym (update e fs j)) final)

  -- With a conserved source, a non-solenoidal extra kick cannot be hidden.
  extra : ∀ e fs j old new k → D e ≡ old → Balance old new j →
          D (kick e fs j ⊞ k) ≡ new → D k ≡ zero
  extra e fs j old new k start law final =
    cancel new (chain (mapEq (λ t → t + D k)
                             (sym (propagate e fs j old new start law)))
               (chain (sym (add (kick e fs j) k)) (chain final (sym (neutral new)))))

  -- Static symmetry does not choose a zero sector.
  persists : ∀ e fs old → (D e ≡ old → Empty) → D (sweep e fs) ≡ old → Empty
  persists e fs old wrong final = wrong (chain (sym (boundary e fs)) final)
