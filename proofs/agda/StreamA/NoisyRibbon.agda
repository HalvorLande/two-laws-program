{-# OPTIONS --safe --without-K #-}
module StreamA.NoisyRibbon where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import LawV2.SelfContainmentGenerativity
  using (⊥; ⊥-elim; ¬_; Fin; fin-inj-le; _≤_; s≤s; z≤n; ≤-trans;
         _⊎_; inl; inr; _×_; _,_; sym; trans)

-- A nonzero vector in the kernel has one direction. The analytic reduction
-- in a51.md supplies this classification for each positive phase.
module Pair {Phase Line : Set} (period : Phase → Set)
            (axis : Line) (tilt : Phase → Line)
            (distinct : ∀ x → ¬ (axis ≡ tilt x))
            (unique : ∀ x y → tilt x ≡ tilt y → x ≡ y) where

  CanHide : Phase → Line → Set
  CanHide x l = (period x × (l ≡ axis)) ⊎ (l ≡ tilt x)

  necessary : ∀ x y l → ¬ (x ≡ y) → CanHide x l → CanHide y l →
              period x × period y
  necessary x y l neq (inl (px , _)) (inl (py , _)) = px , py
  necessary x y l neq (inl (_ , p)) (inr q) = ⊥-elim (distinct y (trans (sym p) q))
  necessary x y l neq (inr p) (inl (_ , q)) = ⊥-elim (distinct x (trans (sym q) p))
  necessary x y l neq (inr p) (inr q) = ⊥-elim (neq (unique x y (trans (sym p) q)))

  shared-axis : ∀ x y → period x → period y → CanHide x axis × CanHide y axis
  shared-axis x y px py = inl (px , refl) , inl (py , refl)

-- Finite private detector coins. Each message has ONE hit count for each
-- target, independent of which target was prepared given this message.
mono : ∀ {a b c d} → a ≤ b → c ≤ d → a + c ≤ b + d
mono {b = zero} z≤n q = q
mono {b = suc b} z≤n q = lift (mono {b = b} z≤n q)
  where
  lift : ∀ {m n} → m ≤ n → m ≤ suc n
  lift z≤n = z≤n
  lift (s≤s p) = s≤s (lift p)
mono (s≤s p) q = s≤s (mono p q)

impossible : ∀ {n} → suc n ≤ n → ⊥
impossible {zero} ()
impossible {suc n} (s≤s p) = impossible p

majority-capacity : ∀ {n m} (half : Nat) (send : Fin n → Fin m)
  (hits : Fin m → Fin n → Nat)
  (separated : ∀ k i j → (hits k i + hits k j ≤ half + half) ⊎ (i ≡ j))
  (good : ∀ i → suc half ≤ hits (send i) i) → n ≤ m
majority-capacity {n} half send hits separated good = fin-inj-le send inject
  where
  inject : ∀ {i j : Fin n} → send i ≡ send j → i ≡ j
  inject {i} {j} eq with separated (send i) i j
  ... | inr same = same
  ... | inl bound = ⊥-elim (impossible (≤-trans (mono (good i) lower) bound))
    where
    lower : half ≤ hits (send i) j
    lower rewrite eq = ≤-trans (step half) (good j)
      where
      step : ∀ k → k ≤ suc k
      step zero = z≤n
      step (suc k) = s≤s (step k)

-- Dyadic bracketing for the proved leading interval (2 S, 4 S].
small-lower : 2 * (256 * 65536) ≡ 33554432
small-lower = refl
small-upper : 4 * (256 * 65536) ≡ 67108864
small-upper = refl
large-lower : 2 * (2048 * 65536) ≡ 268435456
large-lower = refl
large-upper : 4 * (2048 * 65536) ≡ 536870912
large-upper = refl
