{-# OPTIONS --safe --without-K #-}

-- Sprint 2, turn 9. Two cuts that tie must answer in the same way to every
-- small change, if the smallest cut decides sharply and the effects of
-- far-apart changes add up. So a net that cannot change its links cannot have
-- movable matter between two such cuts.
--
-- All amounts are whole numbers of some small unit. N regions stand side by side.
module Opus.S2_MustAnswer where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Opus.S2_AreaLaw using (Amounts; module Calc; sym; trans; cong; cong₂)

data ⊥ : Set where

-- ---------------------------------------------------------------- arithmetic

+0 : ∀ a → a + 0 ≡ a
+0 zero = refl
+0 (suc a) = cong suc (+0 a)

+suc : ∀ a b → a + suc b ≡ suc (a + b)
+suc zero b = refl
+suc (suc a) b = cong suc (+suc a b)

+comm : ∀ a b → a + b ≡ b + a
+comm zero b = sym (+0 b)
+comm (suc a) b = trans (cong suc (+comm a b)) (sym (+suc b a))

+assoc : ∀ a b c → (a + b) + c ≡ a + (b + c)
+assoc zero b c = refl
+assoc (suc a) b c = cong suc (+assoc a b c)

pred : Nat → Nat
pred zero = zero
pred (suc n) = n

cancelˡ : ∀ c a b → c + a ≡ c + b → a ≡ b
cancelˡ zero a b p = p
cancelˡ (suc c) a b p = cancelˡ c a b (cong pred p)

amounts : Amounts
amounts = record
  { M = Nat ; _+_ = _+_ ; O = 0 ; assoc = +assoc ; comm = +comm ; nil = λ a → refl
  ; cancel = λ a b c p → cancelˡ c a b (trans (+comm c a) (trans p (+comm b c))) }

open Calc amounts

spread : ∀ N a b → N * (a + b) ≡ N * a + N * b
spread zero a b = refl
spread (suc N) a b = trans (cong ((a + b) +_) (spread N a b))
  (same (env (a ∷ b ∷ N * a ∷ N * b ∷ [])) (v 0 ⊕ v 1 ⊕ (v 2 ⊕ v 3)) (v 0 ⊕ v 2 ⊕ (v 1 ⊕ v 3)) refl)

-- a ≤ b, with the difference shown.
_≤_ : Nat → Nat → Set
a ≤ b = Σ Nat λ k → a + k ≡ b

-- ---------------------------------------------------------------- the worlds

-- G        price of both cuts in empty space, for one region
-- up down  price of the cut that gets cheaper, under the change and under its opposite
-- cost     second-order cost of a change in one region
-- gap      how much the two cuts differ in their answers, beyond that cost
record Setting : Set where
  field
    G up down cost gap : Nat
    differ : up + down + cost + gap ≡ G + G

-- What is asked of N regions. blur is allowed to grow, but more slowly than N.
record World (s : Setting) (N : Nat) : Set where
  open Setting s
  field
    empty all⁺ all⁻ one⁺ one⁻ blur : Nat
    -- the smallest cut decides
    tie : (N * G) ≤ (empty + blur)
    rule⁺ : all⁺ ≤ (N * up + blur)
    rule⁻ : all⁻ ≤ (N * down + blur)
    -- quantum theory, for a change in one region and its exact opposite
    opposite : (empty + empty) ≤ (one⁺ + one⁻ + cost)
    -- the effects of far-apart changes add up:  N (one - empty) ≤ (all - empty) + blur
    adds⁺ : (N * one⁺ + empty) ≤ (all⁺ + N * empty + blur)
    adds⁻ : (N * one⁻ + empty) ≤ (all⁻ + N * empty + blur)

module _ (s : Setting) where
  open Setting s

  six : Nat → Nat
  six b = b + b + (b + b) + (b + b)

  -- The gap of N regions has to hide in six times the blur.
  hides : ∀ N (w : World s N) → (N * gap) ≤ six (World.blur w)
  hides N w with World.tie w | World.rule⁺ w | World.rule⁻ w | World.opposite w | World.adds⁺ w | World.adds⁻ w
  ... | s₁ , e₁ | s₅ , e₅ | s₆ , e₆ | s₂ , e₂ | s₃ , e₃ | s₄ , e₄ =
    s₁ + s₁ + N * s₂ + (s₃ + s₄) + (s₅ + s₆) ,
    from (sym (cong₂ _+_ (cong₂ _+_ (cong₂ _+_ e₇ (cong₂ _+_ e₁ e₁)) (cong₂ _+_ e₅ e₆)) (cong₂ _+_ (cong₂ _+_ e₃ e₄) e₂′)))
      (same (env (N * gap ∷ s₁ ∷ N * s₂ ∷ s₃ ∷ s₄ ∷ s₅ ∷ s₆ ∷ blur ∷ N * up ∷ N * down ∷ N * cost ∷ N * G
                  ∷ empty ∷ all⁺ ∷ all⁻ ∷ N * one⁺ ∷ N * one⁻ ∷ N * empty ∷ []))
        (v 0 ⊕ (v 1 ⊕ v 1 ⊕ v 2 ⊕ (v 3 ⊕ v 4) ⊕ (v 5 ⊕ v 6))
          ⊕ (((v 11 ⊕ v 11) ⊕ ((v 12 ⊕ v 7) ⊕ (v 12 ⊕ v 7)) ⊕ ((v 8 ⊕ v 7) ⊕ (v 9 ⊕ v 7)))
             ⊕ (((v 13 ⊕ v 17 ⊕ v 7) ⊕ (v 14 ⊕ v 17 ⊕ v 7)) ⊕ (v 15 ⊕ v 16 ⊕ v 10))))
        ((v 7 ⊕ v 7 ⊕ (v 7 ⊕ v 7) ⊕ (v 7 ⊕ v 7))
          ⊕ (((v 8 ⊕ v 9 ⊕ v 10 ⊕ v 0) ⊕ ((v 11 ⊕ v 1) ⊕ (v 11 ⊕ v 1)) ⊕ ((v 13 ⊕ v 5) ⊕ (v 14 ⊕ v 6)))
             ⊕ (((v 15 ⊕ v 12 ⊕ v 3) ⊕ (v 16 ⊕ v 12 ⊕ v 4)) ⊕ (v 17 ⊕ v 17 ⊕ v 2)))) refl)
    where
    open World w
    three : ∀ a b c → N * (a + b + c) ≡ N * a + N * b + N * c
    three a b c = trans (spread N (a + b) c) (cong (_+ N * c) (spread N a b))
    e₂′ : N * empty + N * empty + N * s₂ ≡ N * one⁺ + N * one⁻ + N * cost
    e₂′ = trans (sym (three empty empty s₂)) (trans (cong (N *_) e₂) (three one⁺ one⁻ cost))
    e₇ : N * up + N * down + N * cost + N * gap ≡ N * G + N * G
    e₇ = trans (cong (_+ N * gap) (sym (three up down cost)))
          (trans (sym (spread N (up + down + cost) gap)) (trans (cong (N *_) differ) (spread N G G)))

  -- If the blur grows more slowly than the number of regions, there is no gap.
  no-gap : (w : ∀ N → World s N) → (Σ Nat λ N → suc (six (World.blur (w N))) ≤ N) → gap ≡ 0
  no-gap w (N , j , far) with gap | hides N (w N)
  ... | zero | _ = refl
  ... | suc g | k , p = absurd (too-many (N * g + k + j) N chain)
    where
    absurd : {A : Set} → ⊥ → A
    absurd ()
    too-many : ∀ a n → suc (n + a) ≡ n → ⊥
    too-many a zero ()
    too-many a (suc n) q = too-many a n (cong pred q)
    one-more : ∀ n m → n * suc m ≡ n + n * m
    one-more zero m = refl
    one-more (suc n) m = cong suc (trans (cong (m +_) (one-more n m))
      (same (env (m ∷ n ∷ n * m ∷ [])) (v 0 ⊕ (v 1 ⊕ v 2)) (v 1 ⊕ (v 0 ⊕ v 2)) refl))
    chain : suc (N + (N * g + k + j)) ≡ N
    chain = trans (cong suc (trans
      (same (env (N ∷ N * g ∷ k ∷ j ∷ [])) (v 0 ⊕ (v 1 ⊕ v 2 ⊕ v 3)) (v 0 ⊕ v 1 ⊕ v 2 ⊕ v 3) refl)
      (cong (_+ j) (trans (cong (_+ k) (sym (one-more N g))) p)))) far
