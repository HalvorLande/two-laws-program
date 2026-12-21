{-# OPTIONS --safe --without-K #-}
-- Work labels represent mutually orthogonal *occupied* branches.
-- A permutation of basis labels extends linearly to a unitary.
module RecordGeometry.CopyAccess where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Bool using (Bool; true; false)

data Empty : Set where

absurd : ∀ {P : Set} → Empty → P
absurd ()

data Dec (P : Set) : Set where
  yes : P → Dec P
  no : (P → Empty) → Dec P

flipEq : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
flipEq refl = refl

join : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
join refl p = p

mapEq : ∀ {A B : Set} (f : A → B) {x y} → x ≡ y → f x ≡ f y
mapEq f refl = refl

-- If two occupied labels look alike to the controller, every reversible
-- perfect reset must distinguish them in its waste output.
module Necessary (X V W : Set) (view : X → V) (garbage : X → W)
                 (recover : V → W → X)
                 (undo : ∀ x → recover (view x) (garbage x) ≡ x) where

  distinguish : ∀ {x y} → view x ≡ view y → garbage x ≡ garbage y → x ≡ y
  distinguish {x} {y} sameView sameWaste =
    join (flipEq (undo x))
    (join (mapEq (λ v → recover v (garbage x)) sameView)
    (join (mapEq (recover (view y)) sameWaste) (undo y)))

  collision : ∀ {x y} → (x ≡ y → Empty) → view x ≡ view y →
              garbage x ≡ garbage y → Empty
  collision ne v w = ne (distinguish v w)

-- A readable copy that identifies the occupied work label permits
-- a controlled transposition on the full basis, leaving the copy intact.
module Sufficient (X V : Set) (blank : X)
                  (eq : ∀ x y → Dec (_≡_ {A = X} x y))
                  (read : V → X) where

  swap : X → X → X
  swap a x with eq x a
  ... | yes _ = blank
  ... | no _ with eq x blank
  ...   | yes _ = a
  ...   | no _ = x

  at-a : ∀ a → swap a a ≡ blank
  at-a a with eq a a
  ... | yes _ = refl
  ... | no ne = absurd (ne refl)

  at-blank : ∀ a → swap a blank ≡ a
  at-blank a with eq blank a
  ... | yes p = p
  ... | no _ with eq blank blank
  ...   | yes _ = refl
  ...   | no ne = absurd (ne refl)

  reset : V → X → X
  reset c = swap (read c)

  clears-occupied : ∀ c x → read c ≡ x → reset c x ≡ blank
  clears-occupied c .(read c) refl = at-a (read c)

  involution : ∀ a x → swap a (swap a x) ≡ x
  involution a x with eq x a
  ... | yes p = join (at-blank a) (flipEq p)
  ... | no ne with eq x blank
  ...   | yes p = join (at-a a) (flipEq p)
  ...   | no nb = fixed
    where
      fixed : swap a x ≡ x
      fixed with eq x a
      ... | yes p = absurd (ne p)
      ... | no _ with eq x blank
      ...   | yes p = absurd (nb p)
      ...   | no _ = refl

  undo-reset : ∀ c x → reset c (reset c x) ≡ x
  undo-reset c = involution (read c)

-- A concrete one-bit instance, including the off-support inputs.
xor : Bool → Bool → Bool
xor false x = x
xor true false = true
xor true true = false

copy-clears : ∀ c → xor c c ≡ false
copy-clears false = refl
copy-clears true = refl

copy-reverses : ∀ c x → xor c (xor c x) ≡ x
copy-reverses false x = refl
copy-reverses true false = refl
copy-reverses true true = refl

