{-# OPTIONS --safe --without-K #-}
module StreamA.CompassOrbit where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat)
open import LawV2.SelfContainmentGenerativity
  using (Fin; fzero; fsuc; ¬_; ⊥; cong; trans; sym; _≤_; s≤s;
         ≤-trans; fin-inj-le; Injective)

-- Character values on flip(1,4), flip(2,4), flip(3,4).
data Sign : Set where
  pos neg : Sign

data Label : Set where
  triple : Sign → Sign → Sign → Label

-- The center is the product of the three generators.
center : Label → Sign
center (triple pos pos pos) = pos
center (triple pos pos neg) = neg
center (triple pos neg pos) = neg
center (triple pos neg neg) = pos
center (triple neg pos pos) = neg
center (triple neg pos neg) = pos
center (triple neg neg pos) = pos
center (triple neg neg neg) = neg

axis : Fin 4 → Label
axis fzero = triple neg pos pos
axis (fsuc fzero) = triple pos neg pos
axis (fsuc (fsuc fzero)) = triple pos pos neg
axis (fsuc (fsuc (fsuc fzero))) = triple neg neg neg

index : Label → Fin 4
index (triple neg pos pos) = fzero
index (triple pos neg pos) = fsuc fzero
index (triple pos pos neg) = fsuc (fsuc fzero)
index _ = fsuc (fsuc (fsuc fzero))

recover : ∀ i → index (axis i) ≡ i
recover fzero = refl
recover (fsuc fzero) = refl
recover (fsuc (fsuc fzero)) = refl
recover (fsuc (fsuc (fsuc fzero))) = refl

classify : ∀ l → center l ≡ neg → axis (index l) ≡ l
classify (triple pos pos pos) ()
classify (triple pos pos neg) _ = refl
classify (triple pos neg pos) _ = refl
classify (triple pos neg neg) ()
classify (triple neg pos pos) _ = refl
classify (triple neg pos neg) ()
classify (triple neg neg pos) ()
classify (triple neg neg neg) _ = refl

record Found {n : Nat} (lab : Fin n → Label) (l : Label) : Set where
  field
    slot : Fin n
    value : lab slot ≡ l
open Found

-- Only the permutation closure of the four odd labels is needed.
module Slots {n : Nat} (lab : Fin n → Label)
  (closed : ∀ i → Found lab (axis i) → ∀ j → Found lab (axis j)) where

  lower : ∀ k → center (lab k) ≡ neg → 4 ≤ n
  lower k odd = fin-inj-le take distinct
    where
    seed : Found lab (axis (index (lab k)))
    seed = record { slot = k ; value = sym (classify (lab k) odd) }
    all : ∀ j → Found lab (axis j)
    all = closed _ seed
    take : Fin 4 → Fin n
    take j = slot (all j)
    undo : ∀ j → index (lab (take j)) ≡ j
    undo j = trans (cong index (value (all j))) (recover j)
    distinct : Injective take
    distinct {i} {j} eq = trans (sym (undo i)) (trans (cong (λ t → index (lab t)) eq) (undo j))

  small : n ≤ 3 → ∀ k → ¬ (center (lab k) ≡ neg)
  small cap k odd = impossible (≤-trans (lower k odd) cap)
    where
    impossible : 4 ≤ 3 → ⊥
    impossible (s≤s (s≤s (s≤s ())))

-- A kernel rotation in the SAME representation collapses all shifts it moves.
module Routing {Dir Op : Set} (T : Dir → Op) (act : Dir → Dir)
               (conj : Op → Op) (law : ∀ x → conj (T x) ≡ T (act x)) where
  collapse : (∀ a → conj a ≡ a) → ∀ x → T x ≡ T (act x)
  collapse unit x = trans (sym (unit (T x))) (law x)

  visible : Injective T → ∀ x → ¬ (x ≡ act x) → ¬ (∀ a → conj a ≡ a)
  visible faithful x moves unit = moves (faithful (collapse unit x))
