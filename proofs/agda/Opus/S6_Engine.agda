{-# OPTIONS --safe --without-K #-}

-- Sprint 6, turn 15. A machine that brings heat from cold to hot, with a hole in the middle.
--
--   no-room        a rule that loses nothing cannot bring m ways into fewer than m ways
--   engine-stops   if each turn leaves half as many ways outside, and all the hole can hide is h ways,
--                  then after k turns 2^k is at most h. So no such machine runs for ever.
--
-- What is not here: that a hole and two top speeds would make such a machine. That is physics, and it is on the page.

module Opus.S6_Engine where

open import Agda.Builtin.Nat using (zero; suc; _+_; _*_) renaming (Nat to ℕ)

data ⊥ : Set where

data _≡_ {A : Set} (x : A) : A → Set where
  refl : x ≡ x
infix 4 _≡_

sym : {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

trans : {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

cong : {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

subst : {A : Set} (P : A → Set) {x y : A} → x ≡ y → P x → P y
subst P refl p = p

two^ : ℕ → ℕ
two^ zero = 1
two^ (suc k) = two^ k + two^ k

data _≤_ : ℕ → ℕ → Set where
  z≤ : ∀ {n} → zero ≤ n
  s≤ : ∀ {m n} → m ≤ n → suc m ≤ suc n
infix 4 _≤_

data Fin : ℕ → Set where
  fz : ∀ {n} → Fin (suc n)
  fs : ∀ {n} → Fin n → Fin (suc n)

Lossless : {A B : Set} → (A → B) → Set
Lossless f = ∀ x y → f x ≡ f y → x ≡ y

fs-inj : ∀ {n} {i j : Fin n} → fs i ≡ fs j → i ≡ j
fs-inj {suc n} {i} {j} p = cong back p
  where
  back : Fin (suc (suc n)) → Fin (suc n)
  back fz = i
  back (fs k) = k

fz≢fs : ∀ {n} {i : Fin n} → fz ≡ fs i → ⊥
fz≢fs ()

-- take the way i out of the list, and close the gap
out : ∀ {n} (i j : Fin (suc n)) → (i ≡ j → ⊥) → Fin n
out fz fz d with d refl
... | ()
out fz (fs j) d = j
out {suc n} (fs i) fz d = fz
out {suc n} (fs i) (fs j) d = fs (out i j (λ p → d (cong fs p)))

out-inj : ∀ {n} (i j k : Fin (suc n)) (d : i ≡ j → ⊥) (e : i ≡ k → ⊥) → out i j d ≡ out i k e → j ≡ k
out-inj fz fz k d e p with d refl
... | ()
out-inj fz (fs j) fz d e p with e refl
... | ()
out-inj fz (fs j) (fs k) d e p = cong fs p
out-inj {suc n} (fs i) fz fz d e p = refl
out-inj {suc n} (fs i) fz (fs k) d e p with fz≢fs p
... | ()
out-inj {suc n} (fs i) (fs j) fz d e p with fz≢fs (sym p)
... | ()
out-inj {suc n} (fs i) (fs j) (fs k) d e p =
  cong fs (out-inj i j k (λ q → d (cong fs q)) (λ q → e (cong fs q)) (fs-inj p))

no-room : ∀ m n (f : Fin m → Fin n) → Lossless f → m ≤ n
no-room zero n f l = z≤
no-room (suc m) zero f l with f fz
... | ()
no-room (suc m) (suc n) f l = s≤ (no-room m n g g-l)
  where
  apart : ∀ x → f fz ≡ f (fs x) → ⊥
  apart x p = fz≢fs (l fz (fs x) p)
  g : Fin m → Fin n
  g x = out (f fz) (f (fs x)) (apart x)
  g-l : Lossless g
  g-l x y p = fs-inj (l (fs x) (fs y) (out-inj (f fz) (f (fs x)) (f (fs y)) (apart x) (apart y) p))

-- a little arithmetic
+zero : ∀ n → n + zero ≡ n
+zero zero = refl
+zero (suc n) = cong suc (+zero n)

+suc : ∀ m n → m + suc n ≡ suc (m + n)
+suc zero n = refl
+suc (suc m) n = cong suc (+suc m n)

+comm : ∀ m n → m + n ≡ n + m
+comm zero n = sym (+zero n)
+comm (suc m) n = trans (cong suc (+comm m n)) (sym (+suc n m))

≤-drop : ∀ a {m n} → a + m ≤ a + n → m ≤ n
≤-drop zero p = p
≤-drop (suc a) (s≤ p) = ≤-drop a p

data _⊎_ (A B : Set) : Set where
  inl : A → A ⊎ B
  inr : B → A ⊎ B

less-or-not : ∀ m n → (m ≤ n) ⊎ (suc n ≤ m)
less-or-not zero n = inl z≤
less-or-not (suc m) zero = inr (s≤ z≤)
less-or-not (suc m) (suc n) with less-or-not m n
... | inl p = inl (s≤ p)
... | inr p = inr (s≤ p)

≤-refl : ∀ n → n ≤ n
≤-refl zero = z≤
≤-refl (suc n) = s≤ (≤-refl n)

≤-trans : ∀ {a b c} → a ≤ b → b ≤ c → a ≤ c
≤-trans z≤ q = z≤
≤-trans (s≤ p) (s≤ q) = s≤ (≤-trans p q)

≤-add : ∀ a {m n} → m ≤ n → a + m ≤ a + n
≤-add zero p = p
≤-add (suc a) p = s≤ (≤-add a p)

not-suc : ∀ n → suc n ≤ n → ⊥
not-suc zero ()
not-suc (suc n) (s≤ p) = not-suc n p

times-up : ∀ {m n} w → m ≤ n → m * w ≤ n * w
times-up w z≤ = z≤
times-up w (s≤ p) = ≤-add w (times-up w p)

-- if m copies of a room with at least one way fit into n copies, then m is at most n
cancel : ∀ m n w → m * suc w ≤ n * suc w → m ≤ n
cancel m n w p with less-or-not m n
... | inl q = q
... | inr q with not-suc (n * suc w) (≤-trans (s≤ (tail w (n * suc w))) (≤-trans (times-up (suc w) q) p))
  where
  tail : ∀ w x → x ≤ w + x
  tail zero x = ≤-refl x
  tail (suc w) x = ≤-trans (tail w x) (up (w + x))
    where
    up : ∀ n → n ≤ suc n
    up zero = z≤
    up (suc n) = s≤ (up n)
... | ()

-- The machine. Outside there are 2^k * w ways before k turns and w ways after them.
-- All else is as it was, but for what the hole hides, and that is at most h ways.
engine-stops : ∀ k h w (f : Fin (two^ k * suc w) → Fin (h * suc w)) → Lossless f → two^ k ≤ h
engine-stops k h w f l = cancel (two^ k) h w (no-room (two^ k * suc w) (h * suc w) f l)
