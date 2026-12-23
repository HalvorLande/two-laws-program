{-# OPTIONS --safe --without-K #-}

-- Steps 9 and 13: a kind of charge cannot change gradually (collab message 087).
--
-- Set a charge in motion, in many equal small steps. Each step might turn it
-- into another kind of charge. Suppose that no more than M kinds can come up
-- during the first M steps, and that every step can be undone.
--
--   1. Among M + 1 labels below M, two agree.
--   2. So after at most M steps the first kind comes back.
--   3. So after M! steps it is certainly back, whatever the steps did.
--   4. Every motion is made of M! equal smaller ones. So no motion changes
--      the kind.
--
-- Assumed as input: that at most M kinds come up. That is physics (finite
-- entropy on one side of a cut) and argued in the message.
module Opus.Kinds where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import LawV2.SelfContainmentGenerativity
  using (⊥-elim; ¬_; _×_; _,_; _⊎_; inl; inr; cong; sym; trans; subst; _≤_; z≤n; s≤s; _<_; ≤-refl)

------------------------------------------------------------------------
-- Arithmetic

private
  pred : Nat → Nat
  pred zero = zero
  pred (suc n) = n

  +-zero : ∀ a → a + 0 ≡ a
  +-zero zero = refl
  +-zero (suc a) = cong suc (+-zero a)

  +-suc : ∀ a b → a + suc b ≡ suc (a + b)
  +-suc zero b = refl
  +-suc (suc a) b = cong suc (+-suc a b)

  +-comm : ∀ a b → a + b ≡ b + a
  +-comm zero b = sym (+-zero b)
  +-comm (suc a) b = trans (cong suc (+-comm a b)) (sym (+-suc b a))

  +-assoc : ∀ a b c → (a + b) + c ≡ a + (b + c)
  +-assoc zero b c = refl
  +-assoc (suc a) b c = cong suc (+-assoc a b c)

  *-zero : ∀ a → a * 0 ≡ 0
  *-zero zero = refl
  *-zero (suc a) = *-zero a

  *-suc : ∀ a b → a * suc b ≡ a + a * b
  *-suc zero b = refl
  *-suc (suc a) b = cong suc (trans (cong (b +_) (*-suc a b))
    (trans (sym (+-assoc b a (a * b))) (trans (cong (_+ a * b) (+-comm b a)) (+-assoc a b (a * b)))))

  *-comm : ∀ a b → a * b ≡ b * a
  *-comm zero b = sym (*-zero b)
  *-comm (suc a) b = trans (cong (b +_) (*-comm a b)) (sym (*-suc b a))

  up-to : ∀ {i m} → i ≤ suc m → (i ≤ m) ⊎ (i ≡ suc m)
  up-to {zero} z≤n = inl z≤n
  up-to {suc zero} {zero} (s≤s z≤n) = inr refl
  up-to {suc i} {suc m} (s≤s below) with up-to below
  ... | inl small = inl (s≤s small)
  ... | inr same = inr (cong suc same)

  wider : ∀ {i m} → i ≤ m → i ≤ suc m
  wider z≤n = z≤n
  wider (s≤s below) = s≤s (wider below)

  distance : ∀ {i j} → i < j → Σ Nat λ d → j ≡ i + suc d
  distance {zero} {suc j} (s≤s _) = j , refl
  distance {suc i} (s≤s below) with distance below
  ... | d , same = d , cong suc same

  same-number : ∀ (a b : Nat) → (a ≡ b) ⊎ ¬ (a ≡ b)
  same-number zero zero = inl refl
  same-number zero (suc b) = inr λ ()
  same-number (suc a) zero = inr λ ()
  same-number (suc a) (suc b) with same-number a b
  ... | inl same = inl (cong suc same)
  ... | inr other = inr λ same → other (cong pred same)

------------------------------------------------------------------------
-- 1. Among M + 1 labels below M, two agree

private
  -- take the label v out of the list and close the gap
  close : Nat → Nat → Nat
  close zero n = pred n
  close (suc v) zero = zero
  close (suc v) (suc n) = suc (close v n)

  close-keeps-apart : ∀ v a b → ¬ (a ≡ v) → ¬ (b ≡ v) → close v a ≡ close v b → a ≡ b
  close-keeps-apart zero zero b a≠v _ _ = ⊥-elim (a≠v refl)
  close-keeps-apart zero (suc a) zero _ b≠v _ = ⊥-elim (b≠v refl)
  close-keeps-apart zero (suc a) (suc b) _ _ same = cong suc same
  close-keeps-apart (suc v) zero zero _ _ _ = refl
  close-keeps-apart (suc v) zero (suc b) _ _ ()
  close-keeps-apart (suc v) (suc a) zero _ _ ()
  close-keeps-apart (suc v) (suc a) (suc b) a≠v b≠v same =
    cong suc (close-keeps-apart v a b (λ e → a≠v (cong suc e)) (λ e → b≠v (cong suc e)) (cong pred same))

  close-makes-room : ∀ v n m → v < suc m → n < suc m → ¬ (n ≡ v) → close v n < m
  close-makes-room zero zero m _ _ n≠v = ⊥-elim (n≠v refl)
  close-makes-room zero (suc n) m _ (s≤s below) _ = below
  close-makes-room (suc v) zero (suc m) _ _ _ = s≤s z≤n
  close-makes-room (suc v) (suc n) (suc m) (s≤s v-below) (s≤s n-below) n≠v =
    s≤s (close-makes-room v n m v-below n-below (λ e → n≠v (cong suc e)))
  close-makes-room (suc v) n zero (s≤s ()) _ _

  look-for : (f : Nat → Nat) (v m : Nat) → (Σ Nat λ i → (i ≤ m) × (f i ≡ v)) ⊎ (∀ i → i ≤ m → ¬ (f i ≡ v))
  look-for f v zero with same-number (f zero) v
  ... | inl found = inl (zero , (z≤n , found))
  ... | inr other = inr λ { zero z≤n → other }
  look-for f v (suc m) with look-for f v m
  ... | inl (i , (below , found)) = inl (i , (wider below , found))
  ... | inr none with same-number (f (suc m)) v
  ...   | inl found = inl (suc m , (≤-refl , found))
  ...   | inr other = inr λ i below → absent i (up-to below)
    where
    absent : ∀ i → (i ≤ m) ⊎ (i ≡ suc m) → ¬ (f i ≡ v)
    absent i (inl small) = none i small
    absent .(suc m) (inr refl) = other

two-agree : ∀ m (f : Nat → Nat) → (∀ i → i ≤ m → f i < m) → Σ Nat λ i → Σ Nat λ j → (i < j) × ((j ≤ m) × (f i ≡ f j))
two-agree zero f few with few zero z≤n
... | ()
two-agree (suc m) f few with look-for f (f (suc m)) m
... | inl (i , (below , same)) = i , (suc m , (s≤s below , (≤-refl , same)))
... | inr none with two-agree m (λ i → close (f (suc m)) (f i))
                      (λ i below → close-makes-room (f (suc m)) (f i) m (few (suc m) ≤-refl) (few i (wider below)) (none i below))
...   | i , (j , (i<j , (j≤m , same))) =
        i , (j , (i<j , (wider j≤m , close-keeps-apart (f (suc m)) (f i) (f j) (none i (earlier i<j j≤m)) (none j j≤m) same)))
  where
  earlier : ∀ {i j k} → i < j → j ≤ k → i ≤ k
  earlier {zero} _ _ = z≤n
  earlier {suc i} (s≤s below) (s≤s rest) = s≤s (earlier below rest)

------------------------------------------------------------------------
-- 2 and 3. The first kind comes back

factorial : Nat → Nat
factorial zero = 1
factorial (suc m) = suc m * factorial m

private
  divides : ∀ {d m} → suc d ≤ m → Σ Nat λ q → factorial m ≡ q * suc d
  divides {d} {suc m} below with up-to below
  ... | inr refl = factorial m , *-comm (suc m) (factorial m)
  ... | inl small with divides small
  ...   | q , same = suc m * q , trans (cong (suc m *_) same) (sym (*-assoc (suc m) q (suc d)))
    where
    +-* : ∀ a b c → (a + b) * c ≡ a * c + b * c
    +-* zero b c = refl
    +-* (suc a) b c = trans (cong (c +_) (+-* a b c)) (sym (+-assoc c (a * c) (b * c)))

    *-assoc : ∀ a b c → (a * b) * c ≡ a * (b * c)
    *-assoc zero b c = refl
    *-assoc (suc a) b c = trans (+-* b (a * b) c) (cong (b * c +_) (*-assoc a b c))

module _ {Kind : Set} where

  repeat : (Kind → Kind) → Nat → Kind → Kind
  repeat step zero k = k
  repeat step (suc n) k = step (repeat step n k)

  private
    after : ∀ step a b k → repeat step (a + b) k ≡ repeat step a (repeat step b k)
    after step zero b k = refl
    after step (suc a) b k = cong step (after step a b k)

    again : ∀ step m k → repeat step m k ≡ k → ∀ q → repeat step (q * m) k ≡ k
    again step m k back zero = refl
    again step m k back (suc q) =
      trans (after step m (q * m) k) (trans (cong (repeat step m) (again step m k back q)) back)

    cancel : ∀ step undo → (∀ k → undo (step k) ≡ k) → ∀ i m k → repeat step i k ≡ repeat step (i + m) k → k ≡ repeat step m k
    cancel step undo undone zero m k same = same
    cancel step undo undone (suc i) m k same =
      cancel step undo undone i m k (trans (sym (undone _)) (trans (cong undo same) (undone _)))

  module _ (step undo : Kind → Kind) (undone : ∀ k → undo (step k) ≡ k)
    (first : Kind) (M : Nat) (label : Kind → Nat)
    -- at most M kinds come up in the first M steps
    (few : ∀ i → i ≤ M → label (repeat step i first) < M)
    (telling : ∀ i j → i ≤ M → j ≤ M → label (repeat step i first) ≡ label (repeat step j first) →
      repeat step i first ≡ repeat step j first)
    where

    comes-back : Σ Nat λ d → (suc d ≤ M) × (repeat step (suc d) first ≡ first)
    comes-back with two-agree M (λ i → label (repeat step i first)) few
    ... | i , (j , (i<j , (j≤M , same))) with distance i<j
    ...   | d , refl = d , (shorter i j≤M , sym (cancel step undo undone i (suc d) first (telling i _ (start i j≤M) j≤M same)))
      where
      start : ∀ {b c} a → a + b ≤ c → a ≤ c
      start zero _ = z≤n
      start (suc a) (s≤s below) = s≤s (start a below)

      shorter : ∀ {b c} a → a + b ≤ c → b ≤ c
      shorter zero below = below
      shorter (suc a) (s≤s below) = wider (shorter a below)

    certainly-back : repeat step (factorial M) first ≡ first
    certainly-back with comes-back
    ... | d , (small , back) with divides small
    ...   | q , same = subst (λ n → repeat step n first ≡ first) (sym same) (again step (suc d) first back q)

    -- 4. A motion that is made of M! such steps
    no-gradual-change : (motion : Kind → Kind) → (∀ k → motion k ≡ repeat step (factorial M) k) → motion first ≡ first
    no-gradual-change motion made-of-steps = trans (made-of-steps first) certainly-back
