{-# OPTIONS --safe --without-K #-}

module Wall1.JointStep where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import LawV2.SelfContainmentGenerativity using
  (⊥; ¬_; _≤_; _<_; z≤n; s≤s; ≤-refl; ≤-trans; _⊎_; inl; inr)

-- Fixed common scale. g x denotes the scaled gain and c x its cost.
-- Integer units can clear rational denominators on both sides. We test
-- positive-cost admissible offers, so coverage already implies gain.
private
  compare : ∀ a b → (a ≤ b) ⊎ (b < a)
  compare zero b = inl z≤n
  compare (suc a) zero = inr (s≤s z≤n)
  compare (suc a) (suc b) with compare a b
  ... | inl h = inl (s≤s h)
  ... | inr h = inr (s≤s h)

  plus : ∀ {a b c d} → a ≤ b → c ≤ d → a + c ≤ b + d
  plus {b = zero} z≤n y = y
  plus {b = suc b} z≤n y = ≤-trans (plus {b = b} z≤n y) (weak (b + _))
    where
      weak : ∀ n → n ≤ suc n
      weak zero = z≤n
      weak (suc n) = s≤s (weak n)
  plus (s≤s h) y = s≤s (plus h y)

  never : ∀ {n} → n < n → ⊥
  never (s≤s h) = never h

-- A prime joint step from a clear state requires either new joint
-- observations or a saving in stabilization cost, under this bar.
one-enough : ∀ {cx cy cxy gx gy gxy} →
  cx + cy ≤ cxy → gxy ≤ gx + gy → cxy ≤ gxy → (cx ≤ gx) ⊎ (cy ≤ gy)
one-enough {cx} {cy} {cxy} {gx} {gy} cost gain clears
  with compare cx gx | compare cy gy
... | inl a | _ = inl a
... | _ | inl b = inr b
... | inr a | inr b = absurd (never (≤-trans (plus a (≤-trans (weak gy) b))
                                     (≤-trans cost (≤-trans clears gain))))
  where
    weak : ∀ n → n ≤ suc n
    weak zero = z≤n
    weak (suc n) = s≤s (weak n)
    absurd : {X : Set} → ⊥ → X
    absurd ()

obstruction : ∀ {cx cy cxy gx gy gxy} →
  cx + cy ≤ cxy → gxy ≤ gx + gy → ¬ (cx ≤ gx) → ¬ (cy ≤ gy) → ¬ (cxy ≤ gxy)
obstruction cost gain no-x no-y ok with one-enough cost gain ok
... | inl x = no-x x
... | inr y = no-y y
