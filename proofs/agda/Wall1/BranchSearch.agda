{-# OPTIONS --safe --without-K #-}

-- Constructive search over layouts, with a lower bound against all
-- competing direct programs, even ones with different auxiliary symbols.
module Wall1.BranchSearch where

open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.SelfContainmentGenerativity using
  (Fin; fzero; fsuc; ¬_; _≤_; ≤-trans; ≤-refl; s≤s; z≤n; _⊎_; inl; inr; cong; trans; sym; ⊥-elim)
open import LawV2.WeakeningMarginalProvenance using (≤-add-right; +-comm)
open import Wall1.UnitFactors using (Live; eye; pad; fork)
open import Wall1.BranchPivot
open import Wall1.BranchWords hiding (layout)
open import Wall1.BranchPlan using (module Menu)
open import Wall1.DirectedEvidence using (Dec)

private variable
  m n l r : Nat
  v : Word
  x : Live

add-mono : ∀ {a b c d} → a ≤ c → b ≤ d → a + b ≤ c + d
add-mono {b = b} {c} {d} z≤n p = ≤-trans p (right-side c d)
  where
  right-side : ∀ c d → d ≤ c + d
  right-side c d rewrite +-comm c d = ≤-add-right d c
add-mono (s≤s p) q = s≤s (add-mono p q)

at-most : ∀ m n → Dec (m ≤ n)
at-most zero n = inl z≤n
at-most (suc m) zero = inr λ ()
at-most (suc m) (suc n) with at-most m n
... | inl p = inl (s≤s p)
... | inr no = inr λ { (s≤s p) → no p }

here : ∀ x (v : Word) l → Dec (Σ (x ≡ eye) (λ _ → len v ≤ l))
here (pad _) _ _ = inr λ { (() , _) }
here (fork _ _) _ _ = inr λ { (() , _) }
here eye v l with at-most (len v) l
... | inl h = inl (refl , h)
... | inr no = inr λ { (_ , h) → no h }

fits : (l r : Nat) (w : Word) → Dec (Fits l r w)
fits l r [] = inr λ { (fit a [] _ _ ()) ; (fit a (_ ∷ _) _ _ ()) }
fits l r (x ∷ w) with here x w l
... | inl (refl , h) = inl (fit w [] h z≤n refl)
... | inr no with r
...   | zero = inr λ { (fit a [] h _ refl) → no (refl , h)
                      ; (fit a (_ ∷ _) _ () _) }
...   | suc r′ with fits l r′ w
...     | inl (fit a b h i refl) = inl (fit a (x ∷ b) h (s≤s i) refl)
...     | inr bad = inr λ { (fit a [] h _ refl) → no (refl , h)
                          ; (fit a (_ ∷ b) h (s≤s i) refl) → bad (fit a b h i refl) }

bounded : (P : Nat → Set) → (∀ i → Dec (P i)) → (n : Nat) →
          Dec (Σ Nat (λ i → Σ (i ≤ n) (λ _ → P i)))
bounded P test n with test zero
... | inl p = inl (0 , z≤n , p)
... | inr no with n
...   | zero = inr λ { (zero , _ , p) → no p ; (suc _ , () , _) }
...   | suc n′ with bounded (λ i → P (suc i)) (λ i → test (suc i)) n′
...     | inl (i , h , p) = inl (suc i , s≤s h , p)
...     | inr bad = inr λ { (zero , _ , p) → no p
                          ; (suc i , s≤s h , p) → bad (i , h , p) }

each : (P : Fin m → Set) → (∀ i → Dec (P i)) → Dec (∀ i → P i)
each {zero} P test = inl λ ()
each {suc m} P test with test fzero
... | inr no = inr (λ h → no (h fzero))
... | inl h with each (λ i → P (fsuc i)) (λ i → test (fsuc i))
...   | inr bad = inr (λ f → bad (λ i → f (fsuc i)))
...   | inl p = inl λ { fzero → h ; (fsuc i) → p i }

module Finite (w : Fin m → Word) where
  open Menu _ w

  Feasible : Nat → Set
  Feasible d = Σ Layout (λ c → price c ≤ d)

  -- The total budget bounds both sides, so no callback search is needed.
  trial : (d l r : Nat) → Dec (Σ (r + suc l ≤ d) (λ _ → ∀ i → Fits l r (w i)))
  trial d l r with at-most (r + suc l) d
  ... | inr no = inr λ { (h , _) → no h }
  ... | inl h with each (λ i → Fits l r (w i)) (λ i → fits l r (w i))
  ...   | inl p = inl (h , p)
  ...   | inr bad = inr λ { (_ , f) → bad f }

  decide : (d : Nat) → Dec (Feasible d)
  decide d with bounded _ (λ l → bounded _ (trial d l) d) d
  ... | inl (l , _ , r , _ , h , p) = inl (layout l r p , h)
  ... | inr bad = inr λ { (layout l r p , h) →
    bad (l , ≤-trans (to-left l r) h , r , ≤-trans (≤-add-right r (suc l)) h , h , p) }
    where
    to-left : ∀ l r → l ≤ r + suc l
    to-left l r rewrite +-comm r (suc l) = ≤-trans (inc l) (≤-add-right (suc l) r)
      where
      inc : ∀ n → n ≤ suc n
      inc zero = z≤n
      inc (suc n) = s≤s (inc n)

  record Optimum : Set where
    constructor best
    field
      chosen : Layout
      least : ∀ c → price chosen ≤ price c

    evaluator : Realization
    evaluator = compile chosen

    exact-cost : slots (Realization.program evaluator) ≡ price chosen
    exact-cost = upper chosen

    lower-bound : (d : Realization) → price chosen ≤ slots (Realization.program d)
    lower-bound d rewrite lower d = least (extract d)

  either : ∀ n m → (m ≤ n) ⊎ (suc n ≤ m)
  either n zero = inl z≤n
  either zero (suc m) = inr (s≤s z≤n)
  either (suc n) (suc m) with either n m
  ... | inl p = inl (s≤s p)
  ... | inr p = inr (s≤s p)

  shrink : ∀ d → Feasible d → Optimum
  shrink zero (c , h) = best c (λ _ → ≤-trans h z≤n)
  shrink (suc d) (c , h) with decide d
  ... | inl smaller = shrink d smaller
  ... | inr no = best c low
    where
    low : ∀ b → price c ≤ price b
    low b with either d (price b)
    ... | inl p = ⊥-elim (no (b , p))
    ... | inr p = ≤-trans h p

  minimize : Layout → Optimum
  minimize c = shrink (price c) (c , ≤-refl)

  -- A finite menu of direct derivations is already a sufficient
  -- starting budget, once given any common layout for it.
  optimize : Realization → Optimum
  optimize d = minimize (extract d)

  -- A supplied program or valid menu is not needed as a starting
  -- certificate. The sum of the row lengths bounds both useful sides.
  total : ∀ {n} → (Fin n → Word) → Nat
  total {zero} f = zero
  total {suc n} f = len (f fzero) + total (λ i → f (fsuc i))

  inside : ∀ {n} (f : Fin n → Word) i → len (f i) ≤ total f
  inside {suc n} f fzero = ≤-add-right _ _
  inside {suc n} f (fsuc i) rewrite +-comm (len (f fzero)) (total (λ i → f (fsuc i))) =
    ≤-trans (inside (λ i → f (fsuc i)) i) (≤-add-right _ _)

  limit : (i : Fin m) → Fits l r (w i) → Fits (total w) (total w) (w i)
  limit i (fit a b p q e) = fit a b (≤-trans bound-l room) (≤-trans (≤-add-right _ _) room) e
    where
    room : len b + suc (len a) ≤ total w
    room = take (trans (cong len e) (lengths b (eye ∷ a))) (inside w i)
      where
      take : ∀ {i j k} → i ≡ j → i ≤ k → j ≤ k
      take refl h = h
    bound-l : len a ≤ len b + suc (len a)
    bound-l rewrite +-comm (len b) (suc (len a)) =
      ≤-trans (first (len a)) (≤-add-right _ _)
      where
      first : ∀ i → i ≤ suc i
      first zero = z≤n
      first (suc i) = s≤s (first i)

  solve : Optimum ⊎ ¬ Realization
  solve with each (λ i → Fits (total w) (total w) (w i))
                  (λ i → fits (total w) (total w) (w i))
  ... | inl yes = inl (minimize (layout (total w) (total w) yes))
  ... | inr bad = inr (λ d → bad (λ i → limit i (Layout.within (extract d) i)))
