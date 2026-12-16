{-# OPTIONS --safe --without-K #-}

module Wall1.ArchiveNames where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import LawV2.SelfContainmentGenerativity using (cong)
open import Wall1.OrbitDebt using (Rotation; zero; one; two; frame)
open import Wall1.OrbitArchive using (Tree; leaf; split)
open import Wall1.ArchiveScope using (readTree)

-- Postfix encoding. A false tag pushes a leaf with a two-bit rotation
-- and its two signs. A true tag joins the last two completed subtrees.
-- The continuation lets the proof track both unused input and stack.
private
  emit : Tree → List Bool → List Bool
  emit (leaf (frame zero p s)) xs = false ∷ false ∷ false ∷ p ∷ s ∷ xs
  emit (leaf (frame one  p s)) xs = false ∷ false ∷ true  ∷ p ∷ s ∷ xs
  emit (leaf (frame two  p s)) xs = false ∷ true  ∷ false ∷ p ∷ s ∷ xs
  emit (split l r) xs = emit l (emit r (true ∷ xs))

  rotation : Bool → Bool → Rotation
  rotation false false = zero
  rotation false true = one
  rotation true _ = two

  -- The unused rotation pair is an alias. Truncation, stack underflow
  -- and a final stack of the wrong size all yield a default tree.
  run : List Bool → List Tree → List Tree
  run [] stack = stack
  run (false ∷ a ∷ b ∷ p ∷ s ∷ xs) stack =
    run xs (leaf (frame (rotation a b) p s) ∷ stack)
  run (true ∷ xs) (r ∷ l ∷ stack) = run xs (split l r ∷ stack)
  run _ _ = []

  pushed : ∀ t xs stack → run (emit t xs) stack ≡ run xs (t ∷ stack)
  pushed (leaf (frame zero p s)) xs stack = refl
  pushed (leaf (frame one  p s)) xs stack = refl
  pushed (leaf (frame two  p s)) xs stack = refl
  pushed (split l r) xs stack
    rewrite pushed l (emit r (true ∷ xs)) stack
          | pushed r (true ∷ xs) (l ∷ stack) = refl

  finish : List Tree → Tree
  finish (t ∷ []) = t
  finish _ = leaf (frame zero false false)

name : Tree → List Bool
name t = emit t []

parse : List Bool → Tree
parse xs = finish (run xs [])

correct : ∀ t → parse (name t) ≡ t
correct t = cong finish (pushed t [] [])

decoder : List Bool → List Bool → Bool
decoder xs = readTree (parse xs)

reads : ∀ t x → decoder (name t) x ≡ readTree t x
reads t x = cong (λ u → readTree u x) (correct t)
