{-# OPTIONS --safe --without-K #-}

-- The parity cell of the two-sheet cubic lift. Full positions translate
-- in Z^3. The short positive and negative ports have the same action
-- modulo two. A length-four port keeps both parity and sheet.
module RecordGeometry.CubicFlux where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import LawV2.SelfContainmentGenerativity using (¬_; cong; sym; trans)

flip : Bool → Bool
flip false = true
flip true = false

twice : ∀ b → flip (flip b) ≡ b
twice false = refl
twice true = refl

toggle : Bool → Bool → Bool
toggle false s = s
toggle true s = flip s

data Cell : Set where
  at : Bool → Bool → Bool → Bool → Cell

data Axis : Set where
  X Y Z : Axis

step : Axis → Cell → Cell
step X (at x y z s) = at (flip x) y z s
step Y (at x y z s) = at x (flip y) z (toggle x s)
step Z (at x y z s) = at x y (flip z) (toggle x (toggle y s))

exchange : Cell → Cell
exchange (at x y z s) = at x y z (flip s)

distinct : ∀ p → ¬ (exchange p ≡ p)
distinct (at x y z false) ()
distinct (at x y z true) ()

undo : ∀ a p → step a (step a p) ≡ p
undo X (at x y z s) rewrite twice x = refl
undo Y (at false y z s) rewrite twice y = refl
undo Y (at true y z s) rewrite twice y | twice s = refl
undo Z (at false false z s) rewrite twice z = refl
undo Z (at false true z s) rewrite twice z | twice s = refl
undo Z (at true false z s) rewrite twice z | twice s = refl
undo Z (at true true z s) rewrite twice z | twice s | twice s = refl

four : ∀ a p → step a (step a (step a (step a p))) ≡ p
four a p = trans (undo a (step a (step a p))) (undo a p)

data Face : Axis → Axis → Set where
  xy : Face X Y
  xz : Face X Z
  yz : Face Y Z

twist : ∀ {a b} → Face a b → ∀ p →
        step a (step b p) ≡ exchange (step b (step a p))
twist xy (at false y z s) rewrite twice s = refl
twist xy (at true y z s) = refl
twist xz (at false y z s) rewrite twice (toggle y s) = refl
twist xz (at true y z s) = refl
twist yz (at false false z s) rewrite twice s = refl
twist yz (at false true z s) = refl
twist yz (at true false z s) rewrite twice s | twice s = refl
twist yz (at true true z s) rewrite twice s = refl

-- Each plaquette uses one call and one inverse of each axis.
loop : ∀ {a b} → Face a b → ∀ p →
       step a (step b (step a (step b p))) ≡ exchange p
loop {a} {b} face p =
  trans (twist face (step a (step b p)))
        (cong exchange (trans (cong (step b) (undo a (step b p))) (undo b p)))

-- A site-dependent renaming of sheets cannot erase a closed-path flip.
-- A putative trivialization would provide an injective sheet reading
-- at the initial and final position and equal values along the loop.
no-flat-reading : ∀ {Label : Set} (read : Cell → Label) →
  (∀ p → ¬ (read (exchange p) ≡ read p)) →
  ∀ {a b} → Face a b → ∀ p →
  ¬ (read (step a (step b (step a (step b p)))) ≡ read p)
no-flat-reading read separates face p equal =
  separates p (trans (sym (cong read (loop face p))) equal)
