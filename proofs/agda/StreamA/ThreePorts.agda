{-# OPTIONS --safe --without-K #-}
module StreamA.ThreePorts where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.Equality using (_≡_; refl)

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl p = p

cong : ∀ {A B : Set} (f : A → B) {x y} → x ≡ y → f x ≡ f y
cong f refl = refl

carry : ∀ k n → suc k + n ≡ k + suc n
carry zero n = refl
carry (suc k) n = cong suc (carry k n)

-- No field, division, probabilities or order on W. A grid label is
-- an index of a derived conserved quantity, not an assigned weight.
module Grid (W : Set) (z total : W) (_⊕_ : W → W → W)
            (left : ∀ a → (z ⊕ a) ≡ a)
            (cancel : ∀ a b c → (a ⊕ b) ≡ (a ⊕ c) → b ≡ c)
            (N : Nat) (w : Nat → W) (dark : w zero ≡ z)
            (triple : ∀ k i j → k + (i + j) ≡ N →
                      (w k ⊕ (w i ⊕ w j)) ≡ total) where

  drop : ∀ a → (w zero ⊕ a) ≡ a
  drop a = trans (cong (λ t → t ⊕ a) dark) (left a)

  split : ∀ k i j → k + (i + j) ≡ N → w (i + j) ≡ (w i ⊕ w j)
  split k i j e = trans (sym (drop (w (i + j))))
    (cancel (w k) _ _ (trans (triple k zero (i + j) e) (sym (triple k i j e))))

  copies : Nat → W
  copies zero = z
  copies (suc n) = w 1 ⊕ copies n

  linear : ∀ n k → k + n ≡ N → w n ≡ copies n
  linear zero k e = dark
  linear (suc n) k e = trans (split k 1 n e)
    (cong (λ t → w 1 ⊕ t) (linear n (suc k) (trans (carry k n) e)))

  calibrated : copies N ≡ total
  calibrated = trans (sym (linear N zero refl))
    (trans (sym (drop (w N)))
      (trans (sym (drop (w zero ⊕ w N))) (triple zero zero N refl)))
