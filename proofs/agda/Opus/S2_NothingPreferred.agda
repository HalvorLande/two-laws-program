{-# OPTIONS --safe --without-K #-}

-- Sprint 2, turn 11. Why the net answers.
--
-- If nothing is preferred in empty space, a small change can lower the full
-- entropy at second order only. The full entropy is never above the price of the
-- cut. So the price cannot fall at first order, for any change. The opposite
-- change gives the same, so the price does not move at first order at all.
--
-- All amounts are whole numbers of some small unit. N regions stand side by side.
module Opus.S2_NothingPreferred where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Opus.S2_AreaLaw using (Amounts; module Calc; sym; trans; cong; cong₂)
open import Opus.S2_MustAnswer using (⊥; pred; amounts; spread; _≤_)

open Calc amounts

-- G      price of the cut in empty space, for one region
-- moved  price after the change
-- cost   second-order cost of the change
-- gap    how much the price falls beyond that cost
record Change : Set where
  field
    G moved cost gap : Nat
    falls : moved + cost + gap ≡ G

record World (c : Change) (N : Nat) : Set where
  open Change c
  field
    empty changed blur : Nat
    -- in empty space the full entropy is the price of the cut
    tie : (N * G) ≤ (empty + blur)
    -- it is never above the price of the cut
    rule : changed ≤ (N * moved + blur)
    -- nothing preferred: any change lowers it at second order only
    unbeaten : empty ≤ (changed + N * cost)

module _ (c : Change) where
  open Change c

  hides : ∀ N (w : World c N) → (N * gap) ≤ (World.blur w + World.blur w)
  hides N w with World.tie w | World.rule w | World.unbeaten w
  ... | s₁ , e₁ | s₂ , e₂ | s₃ , e₃ =
    s₁ + s₂ + s₃ ,
    from (sym (cong₂ _+_ (cong₂ _+_ parts e₁) (cong₂ _+_ e₂ e₃)))
      (same (env (N * gap ∷ s₁ ∷ s₂ ∷ s₃ ∷ blur ∷ N * moved ∷ N * cost ∷ N * G ∷ empty ∷ changed ∷ []))
        (v 0 ⊕ (v 1 ⊕ v 2 ⊕ v 3) ⊕ ((v 7 ⊕ (v 8 ⊕ v 4)) ⊕ ((v 5 ⊕ v 4) ⊕ (v 9 ⊕ v 6))))
        ((v 4 ⊕ v 4) ⊕ (((v 5 ⊕ v 6 ⊕ v 0) ⊕ (v 7 ⊕ v 1)) ⊕ ((v 9 ⊕ v 2) ⊕ (v 8 ⊕ v 3)))) refl)
    where
    open World w
    parts : N * moved + N * cost + N * gap ≡ N * G
    parts = trans (cong (_+ N * gap) (sym (spread N moved cost)))
              (trans (sym (spread N (moved + cost) gap)) (cong (N *_) falls))

  -- If the blur grows more slowly than the number of regions, nothing falls.
  never-falls : (w : ∀ N → World c N) → (Σ Nat λ N → suc (World.blur (w N) + World.blur (w N)) ≤ N) → gap ≡ 0
  never-falls w (N , j , far) with gap | hides N (w N)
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

-- For every state the price of a cut is what empty space has, less what can be
-- told from empty space behind the cut. Behind the far cut one can tell more.
-- So the near cut costs more, by exactly what is lost from view.
module SecondLaw (Am : Amounts) where
  open Amounts Am using (M; cancel) renaming (_+_ to _⊹_)
  private module C = Calc Am

  second-law : ∀ {full near far told-near told-far lost : M} →
    near ⊹ told-near ≡ full → far ⊹ told-far ≡ full → told-near ⊹ lost ≡ told-far →
    near ≡ far ⊹ lost
  second-law {full} {near} {far} {tn} {tf} {lost} p q r =
    cancel near (far ⊹ lost) tn (trans p (trans (sym q) (trans (cong (far ⊹_) (sym r))
      (C.same (C.env (far ∷ tn ∷ lost ∷ []))
        (C.v 0 C.⊕ (C.v 1 C.⊕ C.v 2)) ((C.v 0 C.⊕ C.v 2) C.⊕ C.v 1) refl))))
