{-# OPTIONS --safe --without-K #-}
module StreamA.ShellBalance where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import LawV2.SelfContainmentGenerativity using (cong; trans; sym)

-- Cell width is the increment in squared radius in a common unit.
-- Put a thin shell at the inner edge of each cell. No equal-spacing premise.
data Cells : Set where
  end : Cells
  cell : Nat → Nat → Cells → Cells

span : Cells → Nat
span end = 0
span (cell m d xs) = d + span xs

-- Linearized volume contribution, stripped of its common prefactor.
scan : Nat → Cells → Nat
scan b end = 0
scan b (cell m d xs) = (b + m) * d + scan (b + m) xs

-- Conformal integral, each shell weighted by remaining squared radius.
weighted : Cells → Nat
weighted end = 0
weighted (cell m d xs) = m * (d + span xs) + weighted xs

unit : ∀ a → a + 0 ≡ a
unit zero = refl
unit (suc a) = cong suc (unit a)

shift : ∀ a b → a + suc b ≡ suc (a + b)
shift zero b = refl
shift (suc a) b = cong suc (shift a b)

comm : ∀ a b → a + b ≡ b + a
comm zero b = sym (unit b)
comm (suc a) b rewrite comm a b = sym (shift b a)

assoc : ∀ a b c → (a + b) + c ≡ a + (b + c)
assoc zero b c = refl
assoc (suc a) b c = cong suc (assoc a b c)

mix : ∀ a b c d → (a + b) + (c + d) ≡ (a + c) + (b + d)
mix a b c d rewrite assoc a b (c + d) | assoc a c (b + d)
                  | sym (assoc b c d) | comm b c | assoc c b d = refl

left : ∀ a b c → (a + b) * c ≡ a * c + b * c
left zero b c = refl
left (suc a) b c rewrite left a b c = sym (assoc c (a * c) (b * c))

right : ∀ a b c → a * (b + c) ≡ a * b + a * c
right zero b c = refl
right (suc a) b c rewrite right a b c = mix b c (a * b) (a * c)

empty : ∀ b → b * 0 ≡ 0
empty zero = refl
empty (suc b) = empty b

balance : ∀ b xs → scan b xs ≡ b * span xs + weighted xs
balance b end rewrite empty b = refl
balance b (cell m d xs)
  rewrite balance (b + m) xs
        | sym (assoc ((b + m) * d) ((b + m) * span xs) (weighted xs))
        | sym (right (b + m) d (span xs))
        | left b m (d + span xs) = assoc (b * (d + span xs)) (m * (d + span xs)) (weighted xs)

all-shells : ∀ xs → scan 0 xs ≡ weighted xs
all-shells = balance 0

-- Equal total mass alone cannot determine the reading.
inner : scan 0 (cell 1 3 (cell 0 1 end)) ≡ 4
inner = refl
outer : scan 0 (cell 0 3 (cell 1 1 end)) ≡ 1
outer = refl
