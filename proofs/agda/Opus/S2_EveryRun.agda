{-# OPTIONS --safe --without-K #-}

-- Sprint 2, turn 3. Law 0 cannot give odds.
--
-- Law 0 says that at every point the other answer was also lawful (`tie`).
-- Lawfulness is judged one step at a time. So in EVERY world with this
-- clause, and not only in the flat history, any sequence of answers
-- whatsoever is written by some lawful history. Whatever holds for the
-- answers of all lawful histories therefore holds for all sequences: no
-- statement about frequencies can follow.
--
-- The second part is what does come for free: counts add when records are
-- put together, and do not see the order.
module Opus.S2_EveryRun where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.SelfContainmentGenerativity
  using (⊥; ⊥-elim; ¬_; _×_; _,_; _⊎_; inl; inr; cong; sym; trans; subst
        ; _≤_; z≤n; s≤s; ≤-refl; ≤-trans; _<_)
open import Wall1.LawZero using (World; Setting; OpenChoices)

------------------------------------------------------------------------
-- 1. Every sequence of answers is lawful

same? : (a b : Bool) → (a ≡ b) ⊎ (¬ (a ≡ b))
same? false false = inl refl
same? true true = inl refl
same? false true = inr λ ()
same? true false = inr λ ()

-- Two answers that both differ from a third one are equal.
third : (a b c : Bool) → ¬ (a ≡ b) → ¬ (c ≡ b) → a ≡ c
third false false c n m = ⊥-elim (n refl)
third true true c n m = ⊥-elim (n refl)
third false true false n m = refl
third false true true n m = ⊥-elim (m refl)
third true false true n m = refl
third true false false n m = ⊥-elim (m refl)

last : ∀ {i m} → i < suc m → (i < m) ⊎ (i ≡ m)
last {zero} {zero} _ = inr refl
last {zero} {suc m} _ = inl (s≤s z≤n)
last {suc i} {zero} (s≤s ())
last {suc i} {suc m} (s≤s p) with last p
... | inl q = inl (s≤s q)
... | inr e = inr (cong suc e)

grow-≤ : ∀ {i n} → i < n → i < suc n
grow-≤ {zero} (s≤s _) = s≤s z≤n
grow-≤ {suc i} (s≤s p) = s≤s (grow-≤ p)

module _ {W : World} {S : Setting W} (choices : OpenChoices S) where
  open World W

  -- The state at time n sees only the acts before n.
  local : ∀ r q n → (∀ i → i < n → r i ≡ q i) → at r n ≡ at q n
  local r q zero _ = refl
  local r q (suc n) agree
    rewrite local r q n (λ i p → agree i (grow-≤ p)) | agree n ≤-refl = refl

  -- Correct one answer, and leave everything before it as it was.
  fix : (s : Nat → Bool) (n : Nat) (r : Run) → Lawful r →
    Σ Run λ q → Lawful q × ((∀ i → i < n → q i ≡ r i) × (writes (q n) ≡ s n))
  fix s n r lawful with same? (writes (r n)) (s n)
  ... | inl yes = r , (lawful , ((λ _ _ → refl) , yes))
  ... | inr no with OpenChoices.tie choices r lawful n
  ...   | q , (ok , (before , other)) =
    q , (ok , (before , third (writes (q n)) (writes (r n)) (s n) other
                          (λ e → no (sym e))))

  module Build (s : Nat → Bool) (start : Run) (ok : Lawful start) where

    stage : Nat → Σ Run Lawful
    stage zero = start , ok
    stage (suc n) with fix s n (fst (stage n)) (snd (stage n))
    ... | q , (lawful , _) = q , lawful

    keeps : ∀ n i → i < n → fst (stage (suc n)) i ≡ fst (stage n) i
    keeps n with fix s n (fst (stage n)) (snd (stage n))
    ... | q , (_ , (before , _)) = before

    right : ∀ n → writes (fst (stage (suc n)) n) ≡ s n
    right n with fix s n (fst (stage n)) (snd (stage n))
    ... | q , (_ , (_ , yes)) = yes

    limit : Run
    limit i = fst (stage (suc i)) i

    stable : ∀ m i → i < m → fst (stage m) i ≡ limit i
    stable (suc m) i p with last p
    ... | inl q = trans (keeps m i q) (stable m i q)
    ... | inr refl = refl

    limit-lawful : Lawful limit
    limit-lawful n = subst (λ x → Legal x (limit n))
      (local (fst (stage (suc n))) limit n (λ i p → stable (suc n) i (grow-≤ p)))
      (snd (stage (suc n)) n)

  every-sequence : (start : Run) → Lawful start → (s : Nat → Bool) →
    Σ Run λ r → Lawful r × (∀ n → writes (r n) ≡ s n)
  every-sequence start ok s = limit , (limit-lawful , right)
    where open Build s start ok

  -- So a claim about answers that all lawful histories obey is empty. (The
  -- claim may only look at the answers themselves.)
  no-law-of-frequency : (start : Run) → Lawful start →
    (Claim : (Nat → Bool) → Set) →
    (∀ s t → (∀ n → s n ≡ t n) → Claim s → Claim t) →
    (∀ r → Lawful r → Claim (λ n → writes (r n))) → ∀ s → Claim s
  no-law-of-frequency start ok Claim respects always s
    with every-sequence start ok s
  ... | r , (lawful , writes-s) = respects _ s writes-s (always r lawful)

------------------------------------------------------------------------
-- 2. What is free: counting

one : Bool → Nat
one false = 0
one true = 1

count : List Bool → Nat
count [] = 0
count (b ∷ bs) = one b + count bs

_++_ : List Bool → List Bool → List Bool
[] ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

+-assoc : ∀ a b c → (a + b) + c ≡ a + (b + c)
+-assoc zero b c = refl
+-assoc (suc a) b c = cong suc (+-assoc a b c)

+-swap : ∀ a b c → a + (b + c) ≡ b + (a + c)
+-swap zero b c = refl
+-swap (suc a) b c = trans (cong suc (+-swap a b c)) (sym (+-suc b (a + c)))
  where
  +-suc : ∀ m n → m + suc n ≡ suc (m + n)
  +-suc zero n = refl
  +-suc (suc m) n = cong suc (+-suc m n)

-- Pooled records: the counts add. With n₁ and n₂ tries the shares k₁/n₁ and
-- k₂/n₂ therefore mix with the weights n₁ and n₂, which is linear mixing.
pool : ∀ xs ys → count (xs ++ ys) ≡ count xs + count ys
pool [] ys = refl
pool (x ∷ xs) ys = trans (cong (one x +_) (pool xs ys))
                         (sym (+-assoc (one x) (count xs) (count ys)))

data Reordered : List Bool → List Bool → Set where
  same : ∀ {xs} → Reordered xs xs
  under : ∀ x {xs ys} → Reordered xs ys → Reordered (x ∷ xs) (x ∷ ys)
  swap : ∀ x y {xs} → Reordered (x ∷ (y ∷ xs)) (y ∷ (x ∷ xs))
  then : ∀ {xs ys zs} → Reordered xs ys → Reordered ys zs → Reordered xs zs

order-free : ∀ {xs ys} → Reordered xs ys → count xs ≡ count ys
order-free same = refl
order-free (under x p) = cong (one x +_) (order-free p)
order-free (swap x y {xs}) = +-swap (one x) (one y) (count xs)
order-free (then p q) = trans (order-free p) (order-free q)
