{-# OPTIONS --safe --without-K #-}

module RecordGeometry.ReconciliationBound where

-- A single finite experiment can bound *every* depth, even on an
-- infinite set of sites. Comparisons use receipt equality only.
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import LawV2.SelfContainmentGenerativity
  using (⊥; ⊥-elim; ¬_; _⊎_; inl; inr; _×_; _,_; _≤_; z≤n; s≤s; ≤-trans; ≤-refl
        ; _<_; Fin; fzero; fsuc; fsuc-inj; Injective; fin-inj-le; cong; trans; sym)

private
  variable n m : Nat

  up : n ≤ suc n
  up {zero} = z≤n
  up {suc k} = s≤s up

  absurd : suc n ≤ n → ⊥
  absurd (s≤s x) = absurd x

  Dec : Set → Set
  Dec A = A ⊎ ¬ A

  test : (i j : Fin n) → Dec (i ≡ j)
  test fzero fzero = inl refl
  test fzero (fsuc _) = inr (λ ())
  test (fsuc _) fzero = inr (λ ())
  test (fsuc i) (fsuc j) with test i j
  ... | inl refl = inl refl
  ... | inr no = inr (λ p → no (fsuc-inj p))

  some : (P : Fin n → Set) → (∀ i → Dec (P i)) → Dec (Σ (Fin n) P)
  some {zero} P d = inr λ { (() , _) }
  some {suc k} P d with d fzero
  ... | inl yes = inl (fzero , yes)
  ... | inr no with some (λ i → P (fsuc i)) (λ i → d (fsuc i))
  ...   | inl (j , y) = inl (fsuc j , y)
  ...   | inr none = inr λ { (fzero , y) → no y ; (fsuc j , y) → none (j , y) }

module Explore (k : Nat) where
  Word = List (Fin k)

  length : Word → Nat
  length [] = zero
  length (a ∷ w) = suc (length w)

  Found : Nat → (Word → Set) → Set
  Found n P = Σ Word (λ w → (length w ≤ n) × P w)

  search : ∀ n (P : Word → Set) → (∀ w → Dec (P w)) → Dec (Found n P)
  search zero P d with d []
  ... | inl y = inl ([] , z≤n , y)
  ... | inr no = inr λ { ([] , _ , y) → no y ; (_ ∷ _ , () , _) }
  search (suc n) P d with d []
  ... | inl y = inl ([] , z≤n , y)
  ... | inr no with some (λ a → Found n (λ w → P (a ∷ w)))
                         (λ a → search n (λ w → P (a ∷ w)) (λ w → d (a ∷ w)))
  ...   | inl (a , w , l , y) = inl (a ∷ w , s≤s l , y)
  ...   | inr none = inr λ { ([] , _ , y) → no y
                            ; (a ∷ w , s≤s l , y) → none (a , w , l , y) }

  -- X may be permutations, with pointwise equality as agreement.
  -- For the balanced experiment the letters are left multiplication
  -- by a basic commutator and conjugation by a signed generator.
  module Bound {X : Set} (_≈_ : X → X → Set)
               (same : ∀ x → x ≈ x)
               (join : ∀ {x y z} → x ≈ y → y ≈ z → x ≈ z)
               (start : X) (step : Fin k → X → X)
               (respect : ∀ a {x y} → x ≈ y → step a x ≈ step a y)
               (r : Nat) (tag : Word → Fin r) where

    run : Word → X
    run [] = start
    run (a ∷ w) = step a (run w)

    Sound : Set
    Sound = ∀ u v → length u ≤ r → length v ≤ r →
            tag u ≡ tag v → run u ≈ run v

    -- A compressed representative can be updated by applying one
    -- more operation and shortening it again.
    Covers : Nat → Set
    Covers n = ∀ w → Found n (λ u → run w ≈ run u)

    Match : Nat → Word → Set
    Match n w = Found n (λ u → tag w ≡ tag u)

    lookup : ∀ n w → Dec (Match n w)
    lookup n w = search n (λ u → tag w ≡ tag u) (λ u → test (tag w) (tag u))

    plateau : Sound → suc n ≤ r → (∀ w → length w ≤ suc n → Match n w) → Covers n
    plateau ok p all [] = [] , z≤n , same start
    plateau ok p all (a ∷ w) with plateau ok p all w
    ... | u , l , e with all (a ∷ u) (s≤s l)
    ...   | v , b , code = v , b , join (respect a e)
          (ok (a ∷ u) v (≤-trans (s≤s l) p) (≤-trans b (≤-trans up p)) code)

    record Pack (n : Nat) : Set where
      field
        sample : Fin (suc n) → Word
        short : ∀ i → length (sample i) ≤ n
        apart : Injective (λ i → tag (sample i))

    add : Pack n → ∀ w → length w ≤ suc n → ¬ Match n w → Pack (suc n)
    add {n} older w l fresh = record { sample = f ; short = b ; apart = inj }
      where
      open Pack older
      f : Fin (suc (suc n)) → Word
      f fzero = w
      f (fsuc i) = sample i
      b : ∀ i → length (f i) ≤ suc n
      b fzero = l
      b (fsuc i) = ≤-trans (short i) up
      inj : Injective (λ i → tag (f i))
      inj {fzero} {fzero} e = refl
      inj {fzero} {fsuc j} e = ⊥-elim (fresh (sample j , short j , e))
      inj {fsuc i} {fzero} e = ⊥-elim (fresh (sample i , short i , sym e))
      inj {fsuc i} {fsuc j} e = cong fsuc (apart e)

    -- A new tag at each level, or an earlier stable layer. A spurious
    -- distinction in the encoder may delay stabilization but cannot
    -- invalidate a positive conclusion.
    grow : Sound → ∀ n → n ≤ r → (Σ Nat (λ i → (i < n) × Covers i)) ⊎ Pack n
    grow ok zero p = inr record
      { sample = λ _ → [] ; short = λ _ → z≤n
      ; apart = λ { {fzero} {fzero} e → refl } }
    grow ok (suc n) p with grow ok n (≤-trans up p)
    ... | inl (i , le , done) = inl (i , ≤-trans le up , done)
    ... | inr older with search (suc n) (λ w → ¬ Match n w) (miss n)
      where
      miss : ∀ i w → Dec (¬ Match i w)
      miss i w with lookup i w
      ... | inl x = inr (λ no → no x)
      ... | inr no = inl no
    ...   | inl (w , l , no) = inr (add older w l no)
    ...   | inr none = inl (n , ≤-refl , plateau ok p all)
      where
      all : ∀ w → length w ≤ suc n → Match n w
      all w l with lookup n w
      ... | inl yes = yes
      ... | inr no = ⊥-elim (none (w , l , no))

    finite-test : Sound → Σ Nat (λ i → (i < r) × Covers i)
    finite-test ok with grow ok r ≤-refl
    ... | inl result = result
    ... | inr pack = ⊥-elim (absurd (fin-inj-le (λ i → tag (Pack.sample pack i))
                                              (Pack.apart pack)))
