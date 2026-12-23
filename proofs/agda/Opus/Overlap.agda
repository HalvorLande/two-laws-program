{-# OPTIONS --safe --without-K #-}

-- More labels than room: the labels must overlap, and by how much.
--
-- K loads leave K states of a system with N dimensions. State a has the
-- components v a i. The overlap of two states is Σᵢ v a i · v b i.
--
--   1. The squared overlaps of all pairs, summed, are at least the sum
--      over the N directions of (total weight in that direction)².
--   2. If every component squares to one, that is N·K·K. The pairs of a
--      state with itself account for only K·N·N. So with K > N the pairs
--      of different loads cannot all have overlap zero. No choice of
--      signs avoids it.
--
-- The proof throws away the terms i ≠ j, which are squares. It needs a
-- commutative ring with an order in which squares are not negative, such
-- as the real numbers. Complex components count as two real ones.
--
-- What this does not say: which pairs overlap. One given pair can have
-- overlap zero (verification/probes_opus/t029_one_channel.py, part B).
module Opus.Overlap where

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
open import LawV2.SelfContainmentGenerativity
  using (cong; sym; trans; subst; Fin; fzero; fsuc)

record Numbers : Set₁ where
  infixl 6 _+_
  infixl 7 _·_
  infix 4 _≤_
  field
    R : Set
    𝟎 𝟏 : R
    _+_ _·_ : R → R → R
    _≤_ : R → R → Set
    +-assoc : ∀ x y z → (x + y) + z ≡ x + (y + z)
    +-comm : ∀ x y → x + y ≡ y + x
    +-zero : ∀ x → 𝟎 + x ≡ x
    ·-assoc : ∀ x y z → (x · y) · z ≡ x · (y · z)
    ·-comm : ∀ x y → x · y ≡ y · x
    ·-zero : ∀ x → x · 𝟎 ≡ 𝟎
    ·-dist : ∀ x y z → x · (y + z) ≡ x · y + x · z
    ≤-refl : ∀ {x} → x ≤ x
    ≤-trans : ∀ {x y z} → x ≤ y → y ≤ z → x ≤ z
    +-mono : ∀ {x y z w} → x ≤ y → z ≤ w → x + z ≤ y + w
    square : ∀ x → 𝟎 ≤ x · x

module Sums (numbers : Numbers) where
  open Numbers numbers

  sum : ∀ n → (Fin n → R) → R
  sum zero f = 𝟎
  sum (suc n) f = f fzero + sum n (λ i → f (fsuc i))

  private
    cong₂ : ∀ {a b c d} (f : R → R → R) → a ≡ b → c ≡ d → f a c ≡ f b d
    cong₂ f refl refl = refl

    interchange : ∀ a b c d → (a + b) + (c + d) ≡ (a + c) + (b + d)
    interchange a b c d =
      trans (+-assoc a b (c + d))
     (trans (cong (a +_) (trans (sym (+-assoc b c d))
                         (trans (cong (_+ d) (+-comm b c)) (+-assoc c b d))))
            (sym (+-assoc a c (b + d))))

    regroup : ∀ a b c d → (a · b) · (c · d) ≡ (a · c) · (b · d)
    regroup a b c d =
      trans (·-assoc a b (c · d))
     (trans (cong (a ·_) (trans (sym (·-assoc b c d))
                         (trans (cong (_· d) (·-comm b c)) (·-assoc c b d))))
            (sym (·-assoc a c (b · d))))

  sum-cong : ∀ n {f g : Fin n → R} → (∀ i → f i ≡ g i) → sum n f ≡ sum n g
  sum-cong zero e = refl
  sum-cong (suc n) e = cong₂ _+_ (e fzero) (sum-cong n (λ i → e (fsuc i)))

  sum-mono : ∀ n {f g : Fin n → R} → (∀ i → f i ≤ g i) → sum n f ≤ sum n g
  sum-mono zero p = ≤-refl
  sum-mono (suc n) p = +-mono (p fzero) (sum-mono n (λ i → p (fsuc i)))

  sum-zero : ∀ n → sum n (λ _ → 𝟎) ≡ 𝟎
  sum-zero zero = refl
  sum-zero (suc n) = trans (+-zero _) (sum-zero n)

  sum-+ : ∀ n (f g : Fin n → R) → sum n f + sum n g ≡ sum n (λ i → f i + g i)
  sum-+ zero f g = +-zero 𝟎
  sum-+ (suc n) f g =
    trans (interchange _ _ _ _)
          (cong (f fzero + g fzero +_) (sum-+ n (λ i → f (fsuc i)) (λ i → g (fsuc i))))

  swap : ∀ n m (f : Fin n → Fin m → R) →
    sum n (λ i → sum m (λ j → f i j)) ≡ sum m (λ j → sum n (λ i → f i j))
  swap zero m f = sym (sum-zero m)
  swap (suc n) m f =
    trans (cong (sum m (f fzero) +_) (swap n m (λ i → f (fsuc i))))
          (sum-+ m (f fzero) (λ j → sum n (λ i → f (fsuc i) j)))

  scale : ∀ n x (f : Fin n → R) → x · sum n f ≡ sum n (λ i → x · f i)
  scale zero x f = ·-zero x
  scale (suc n) x f =
    trans (·-dist x _ _) (cong (x · f fzero +_) (scale n x (λ i → f (fsuc i))))

  product : ∀ n m (f : Fin n → R) (g : Fin m → R) →
    sum n f · sum m g ≡ sum n (λ i → sum m (λ j → f i · g j))
  product n m f g =
    trans (·-comm _ _)
   (trans (scale n (sum m g) f)
          (sum-cong n (λ i → trans (·-comm _ _) (scale m (f i) g))))

  none-negative : ∀ n (f : Fin n → R) → (∀ i → 𝟎 ≤ f i) → 𝟎 ≤ sum n f
  none-negative n f p = subst (_≤ sum n f) (sum-zero n) (sum-mono n p)

  one-of : ∀ n (f : Fin n → R) → (∀ i → 𝟎 ≤ f i) → ∀ i → f i ≤ sum n f
  one-of (suc n) f p fzero =
    subst (_≤ sum (suc n) f) (trans (+-comm _ _) (+-zero _))
          (+-mono ≤-refl (none-negative n (λ i → f (fsuc i)) (λ i → p (fsuc i))))
  one-of (suc n) f p (fsuc i) =
    subst (_≤ sum (suc n) f) (+-zero _)
          (+-mono (p fzero) (one-of n (λ k → f (fsuc k)) (λ k → p (fsuc k)) i))

  ----------------------------------------------------------------------
  -- K states in N dimensions

  module States (K N : Nat) (v : Fin K → Fin N → R) where

    inner : Fin K → Fin K → R
    inner a b = sum N (λ i → v a i · v b i)

    -- The same table seen from the other side.
    shared : Fin N → Fin N → R
    shared i j = sum K (λ a → v a i · v a j)

    all-pairs : R
    all-pairs = sum K (λ a → sum K (λ b → inner a b · inner a b))

    two-views : all-pairs ≡ sum N (λ i → sum N (λ j → shared i j · shared i j))
    two-views =
      trans (sum-cong K (λ a → trans (sum-cong K (λ b → product N N _ _)) (swap K N _)))
     (trans (swap K N _)
            (sum-cong N (λ i →
              trans (sum-cong K (λ a → swap K N _))
             (trans (swap K N _)
                    (sum-cong N (λ j →
                      trans (sum-cong K (λ a → sum-cong K (λ b → regroup _ _ _ _)))
                            (sym (product K K _ _))))))))

    floor : sum N (λ i → shared i i · shared i i) ≤ all-pairs
    floor = subst (sum N (λ i → shared i i · shared i i) ≤_) (sym two-views)
      (sum-mono N (λ i → one-of N (λ j → shared i j · shared i j) (λ j → square _) i))

    -- Components that square to one: N·K·K, with counting done by sums of ones.
    ones : Nat → R
    ones n = sum n (λ _ → 𝟏)

    flat-floor : (∀ a i → v a i · v a i ≡ 𝟏) → sum N (λ _ → ones K · ones K) ≤ all-pairs
    flat-floor flat = subst (_≤ all-pairs)
      (sum-cong N (λ i → cong (λ t → t · t) (sum-cong K (λ a → flat a i)))) floor

    flat-self : (∀ a i → v a i · v a i ≡ 𝟏) → ∀ a → inner a a ≡ ones N
    flat-self flat a = sum-cong N (flat a)
