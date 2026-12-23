{-# OPTIONS --safe --without-K #-}

-- Two facts about the vacuum and its symmetries.
--
--   1. If a rule has exactly one best state, that state has every
--      symmetry of the rule. In its exact form, principle C makes the
--      vacuum the only state with the least η·Area − entropy. So the
--      vacuum cannot prefer a direction or a frame that the area rule
--      does not already prefer.
--   2. A flow that brings every state back sooner or later cannot be
--      one-way. If it never lets anything out of a set, it never lets
--      anything in either.
--   3. A reversible flow on finitely many states always brings every
--      state back. So a one-way horizon needs unlimited room.
--
-- What this does not say: that the flow of the vacuum is one-way in an
-- unlimited world. That is a premise (collab message 031).
module Opus.OneWay where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import LawV2.SelfContainmentGenerativity
  using (⊥-elim; ¬_; _×_; _,_; _⊎_; inl; inr; cong; sym; trans; subst
        ; _≤_; z≤n; s≤s; ≤-refl; _<_; Fin; fzero; fsuc)
open import Opus.HiddenCharge using (two-end-alike)

------------------------------------------------------------------------
-- 1. One best state

-- `Best s` may be any property, for example "no state has a lower value".
inherits : ∀ {State : Set} (Best : State → Set) →
  (∀ {s t} → Best s → Best t → s ≡ t) →
  (move : State → State) → (∀ {s} → Best s → Best (move s)) →
  ∀ {vacuum} → Best vacuum → move vacuum ≡ vacuum
inherits Best only move symmetric best = only (symmetric best) best

------------------------------------------------------------------------
-- 2. What returns is not one-way

times : ∀ {X : Set} → Nat → (X → X) → X → X
times zero f x = x
times (suc n) f x = f (times n f x)

module _ {X : Set} (f : X → X) where

  private
    later : ∀ n x → times n f (f x) ≡ f (times n f x)
    later zero x = refl
    later (suc n) x = cong f (later n x)

    stays : (Beyond : X → Set) → (∀ {x} → Beyond x → Beyond (f x)) →
      ∀ n {x} → Beyond x → Beyond (times n f x)
    stays Beyond keeps zero b = b
    stays Beyond keeps (suc n) b = keeps (stays Beyond keeps n b)

  Returns : Set
  Returns = ∀ x → Σ Nat λ n → times (suc n) f x ≡ x

  no-way-in : Returns → (Beyond : X → Set) → (∀ {x} → Beyond x → Beyond (f x)) →
    ∀ {x} → Beyond (f x) → Beyond x
  no-way-in back Beyond keeps {x} b with back x
  ... | n , home = subst Beyond (trans (later n x) home) (stays Beyond keeps n b)

------------------------------------------------------------------------
-- 3. Finite room

private
  toNat : ∀ {n} → Fin n → Nat
  toNat fzero = zero
  toNat (fsuc i) = suc (toNat i)

  toNat-one : ∀ {n} {i j : Fin n} → toNat i ≡ toNat j → i ≡ j
  toNat-one {i = fzero} {fzero} e = refl
  toNat-one {i = fsuc i} {fsuc j} e = cong fsuc (toNat-one (down e))
    where
    down : ∀ {a b} → suc a ≡ suc b → a ≡ b
    down refl = refl

  -- Two different numbers: one is the other plus something.
  gap : ∀ a b → ¬ (a ≡ b) → (Σ Nat λ d → b ≡ a + suc d) ⊎ (Σ Nat λ d → a ≡ b + suc d)
  gap zero zero ne = ⊥-elim (ne refl)
  gap zero (suc b) ne = inl (b , refl)
  gap (suc a) zero ne = inr (a , refl)
  gap (suc a) (suc b) ne with gap a b (λ e → ne (cong suc e))
  ... | inl (d , e) = inl (d , cong suc e)
  ... | inr (d , e) = inr (d , cong suc e)

module _ {n : Nat} (f : Fin n → Fin n) (one : ∀ {x y} → f x ≡ f y → x ≡ y) where

  private
    undo : ∀ a d x → times a f x ≡ times (a + suc d) f x → times (suc d) f x ≡ x
    undo zero d x e = sym e
    undo (suc a) d x e = undo a d x (one e)

  returns : Returns f
  returns x with two-end-alike {suc n} {n} ≤-refl (λ i → times (toNat i) f x)
  ... | i , j , apart , hit with gap (toNat i) (toNat j) (λ e → apart (toNat-one e))
  ... | inl (d , e) = d , undo (toNat i) d x (trans hit (cong (λ k → times k f x) e))
  ... | inr (d , e) = d , undo (toNat j) d x (trans (sym hit) (cong (λ k → times k f x) e))

  -- In finite room, nothing that is one-way for a reversible flow exists.
  finite-room : (Beyond : Fin n → Set) → (∀ {x} → Beyond x → Beyond (f x)) →
    ∀ {x} → Beyond (f x) → Beyond x
  finite-room = no-way-in f returns
