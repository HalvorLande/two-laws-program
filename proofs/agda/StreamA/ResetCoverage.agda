{-# OPTIONS --safe --without-K #-}
module StreamA.ResetCoverage where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)

data Empty : Set where
_≢_ : {A : Set} → A → A → Set
x ≢ y = x ≡ y → Empty

-- A shared suffix separates two machine states when exactly one accepts.
module Audit {ID State : Set} (advance : State → ID → State)
             (accept : State → Bool) where
  run : State → List ID → State
  run s [] = s
  run s (x ∷ xs) = run (advance s x) xs

  separate : ∀ s t suffix → accept (run s suffix) ≡ true →
             accept (run t suffix) ≡ false → s ≢ t
  separate s .s suffix yes no refl = clash (accept (run s suffix)) yes no
    where
    clash : ∀ b → b ≡ true → b ≡ false → Empty
    clash true _ ()
    clash false () _

-- A certificate of complete coverage must exclude every open port.
data AllClosed : List Bool → Set where
  done : AllClosed []
  close : ∀ {xs} → AllClosed xs → AllClosed (true ∷ xs)

data Bypass : List Bool → Set where
  here : ∀ {xs} → Bypass (false ∷ xs)
  later : ∀ {b xs} → Bypass xs → Bypass (b ∷ xs)

data Verdict (xs : List Bool) : Set where
  safe : AllClosed xs → Verdict xs
  leak : Bypass xs → Verdict xs

audit : ∀ xs → Verdict xs
audit [] = safe done
audit (false ∷ xs) = leak here
audit (true ∷ xs) with audit xs
... | safe ok = safe (close ok)
... | leak p = leak (later p)

exclusive : ∀ {xs} → AllClosed xs → Bypass xs → Empty
exclusive (close ok) (later p) = exclusive ok p

infix 4 _≤_
data _≤_ : Nat → Nat → Set where
  z : ∀ {n} → 0 ≤ n
  s : ∀ {m n} → m ≤ n → suc m ≤ suc n

same : ∀ n → n ≤ n
same zero = z
same (suc n) = s (same n)

inc : ∀ {x y} → x ≤ y → x ≤ suc y
inc z = z
inc (s p) = s (inc p)

plus : ∀ {a b c d} → a ≤ b → c ≤ d → a + c ≤ b + d
plus {b = zero} z q = q
plus {b = suc b} z q = inc (plus {b = b} z q)
plus (s p) q = s (plus p q)

-- A packet lane reads at most one receipt in each slot.
data Reads (lanes : Nat) : Nat → Nat → Set where
  start : Reads lanes 0 0
  slot : ∀ {t n k} → k ≤ lanes → Reads lanes t n → Reads lanes (suc t) (k + n)

capacity : ∀ {lanes t n} → Reads lanes t n → n ≤ t * lanes
capacity start = z
capacity (slot h r) = plus h (capacity r)

-- For any scale: (1 - nu) <= 3d + w and 3w <= 1 + 12d
-- imply 2 <= 21d + 3nu. Cleared terms are grouped at input.
chain : ∀ {a b c} → a ≤ b → b ≤ c → a ≤ c
chain z _ = z
chain (s p) (s q) = s (chain p q)

cancel : ∀ u {a b} → u + a ≤ u + b → a ≤ b
cancel zero p = p
cancel (suc u) (s p) = cancel u p

clear : ∀ u v w e → u + 2 * u ≤ 3 * w + (9 * v + 3 * e) →
        3 * w ≤ u + 12 * v → 2 * u ≤ 21 * v + 3 * e
clear u v w e p q = cancel u (chain p (rhs u v e q))
  where
  assoc : ∀ a b c → (a + b) + c ≡ a + (b + c)
  assoc zero b c = refl
  assoc (suc a) b c rewrite assoc a b c = refl
  collect : ∀ a b x → a * x + b * x ≡ (a + b) * x
  collect zero b x = refl
  collect (suc a) b x rewrite assoc x (a * x) (b * x) | collect a b x = refl
  sym : ∀ {m n : Nat} → m ≡ n → n ≡ m
  sym refl = refl
  rhs : ∀ u v e → 3 * w ≤ u + 12 * v →
        3 * w + (9 * v + 3 * e) ≤ u + (21 * v + 3 * e)
  rhs a b c h rewrite sym (collect 12 9 b) | assoc (12 * b) (9 * b) (3 * c)
                      | sym (assoc a (12 * b) (9 * b + 3 * c)) =
    plus h (same _)

-- nu <= 1/10 gives T <= 1243 sqrt(2) / 210.
-- Thus p < 849/1000. Even a further 1% arbitrary contamination
-- fits inside the original A44 funded test price 109/128.
root-margin : 2 * (31075 * 31075) + 2401426 ≡ 43974 * 43974
root-margin = refl

combined-margin : 128 * (99 * 849 + 1000) + 13472 ≡ 109 * 100000
combined-margin = refl
