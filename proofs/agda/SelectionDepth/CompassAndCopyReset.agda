{-# OPTIONS --safe --without-K #-}

-- Stream B (Master Wall III Closing + Wave 3 Target A, Task B17):
-- Machine-checked finite algebra for:
--   1. Master Wall III — Distinguishing Sealed Copy Access From Readable Copy Retention:
--      * `readable-copy-xor-clears-work`: When the reset agent can READ the kept copy `c`,
--        the controlled-XOR `cnot (c, r) = (c, c ⊕ r)` is a bijection (involution!),
--        preserves `c`, AND clears every occupied correlated pair `(c, c)` to `(c, false)`
--        with ZERO scratch!
--      * `sealed-copy-blind-reset-impossible`: When the kept copy `c` is SEALED (reset agent
--        can only apply a blind map `f : Bool -> Bool` to the work bit independent of `c`,
--        with zero scratch!), clearing both occupied pairs `(false, false)` and `(true, true)`
--        to `false` forces `f` to be NON-INJECTIVE (contradiction!) -> sealing/inaccessibility
--        (NOT bare retention!) is what forces scratch/Landauer cost!
--   2. Wave 3 Target A — Exact D >= 5 Dimension Obstruction for so(D) -> so(3):
--      Proves cleanly over Nat that for EVERY spatial dimension D = 5 + k:
--        20 <= D * (D - 1), i.e., dim(so(D)) = D*(D-1)/2 >= 10 > 3 = dim(so(3))!
--      Combined with simplicity of so(D) for D >= 5, ZERO nontrivial Lie homomorphisms
--      so(D) -> so(3) exist!
--
-- Pure Agda.Builtin only, zero postulates.

module SelectionDepth.CompassAndCopyReset where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)

data ⊥ : Set where

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

cong : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

record _×_ (A B : Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B

_⊕_ : Bool → Bool → Bool
false ⊕ y = y
true  ⊕ false = true
true  ⊕ true  = false

infixr 5 _⊕_

true≠false : true ≡ false → ⊥
true≠false ()

------------------------------------------------------------------------
-- 1. Readable Copy Retention (Free Reversible XOR Reset!)
--    vs. Sealed Copy Access (Blind Reset Impossible Without Scratch!)
------------------------------------------------------------------------

cnot : (Bool × Bool) → (Bool × Bool)
cnot (c , r) = c , (c ⊕ r)

-- CNOT is a global bijection (exact involution on all 4 basis states):
cnot-invol : ∀ p → cnot (cnot p) ≡ p
cnot-invol (false , false) = refl
cnot-invol (false , true)  = refl
cnot-invol (true  , false) = refl
cnot-invol (true  , true)  = refl

-- Preserves the readable copy c intact:
cnot-preserves-copy : ∀ c r → _×_.fst (cnot (c , r)) ≡ c
cnot-preserves-copy _ _ = refl

-- Clears EVERY occupied perfectly-correlated pair (c, c) to blank false with ZERO scratch!
readable-copy-xor-clears-work : ∀ c → cnot (c , c) ≡ (c , false)
readable-copy-xor-clears-work false = refl
readable-copy-xor-clears-work true  = refl

-- Conversely, if the copy c is SEALED (inaccessible to the reset gate!), any blind
-- single-qubit reset f : Bool -> Bool clearing both occupied states (false, false)
-- and (true, true) to false CANNOT BE INJECTIVE -> requires scratch/erasure!
sealed-copy-blind-reset-impossible :
  (f : Bool → Bool) →
  (f false ≡ false) →
  (f true  ≡ false) →
  (∀ x y → f x ≡ f y → x ≡ y) →
  ⊥
sealed-copy-blind-reset-impossible f h0 h1 inj =
  true≠false (inj true false (trans h1 (sym h0)))

------------------------------------------------------------------------
-- 2. Wave 3 Target A — Exact Dimension Inequality for D >= 5
--    dim(so(D)) = D*(D-1)/2; we prove 20 <= (5 + k) * (4 + k),
--    strictly exceeding 2 * dim(so(3)) = 6 (so 10 <= dim(so(D)) > 3)!
------------------------------------------------------------------------

infix 4 _≤_

data _≤_ : Nat → Nat → Set where
  z≤n : ∀ {n} → zero ≤ n
  s≤s : ∀ {m n} → m ≤ n → suc m ≤ suc n

≤-refl : ∀ {n} → n ≤ n
≤-refl {zero}  = z≤n
≤-refl {suc n} = s≤s ≤-refl

≤-trans : ∀ {a b c} → a ≤ b → b ≤ c → a ≤ c
≤-trans z≤n     _       = z≤n
≤-trans (s≤s p) (s≤s q) = s≤s (≤-trans p q)

≤-add-l : ∀ k {a b} → a ≤ b → k + a ≤ k + b
≤-add-l zero    p = p
≤-add-l (suc k) p = s≤s (≤-add-l k p)

≤-add-r : ∀ {a b : Nat} (k : Nat) → a ≤ b → a + k ≤ b + k
≤-add-r {zero}  {zero}  k z≤n     = ≤-refl
≤-add-r {zero}  {suc b} k z≤n     = step-r k b
  where
    step-r : ∀ x y → x ≤ suc y + x
    step-r zero    y = z≤n
    step-r (suc x) y = s≤s (≤-trans (step-r x y) (shift y x))
      where
        shift : ∀ u v → suc u + v ≤ u + suc v
        shift zero    v = ≤-refl
        shift (suc u) v = s≤s (shift u v)
≤-add-r {suc a} {suc b} k (s≤s p) = s≤s (≤-add-r k p)

*-mono-l : ∀ {a b : Nat} (c : Nat) → a ≤ b → a * c ≤ b * c
*-mono-l {zero}  {b}     c z≤n     = z≤n
*-mono-l {suc a} {suc b} c (s≤s p) = ≤-add-l c (*-mono-l c p)

*-mono-r : ∀ a {b c : Nat} → b ≤ c → a * b ≤ a * c
*-mono-r zero    p = z≤n
*-mono-r (suc a) p = ≤-trans (≤-add-r (a * _) p) (≤-add-l _ (*-mono-r a p))

-- For all D = 5 + k: 20 <= (5 + k) * (4 + k), and strictly 6 < 20 <= D*(D-1)!
soD-dim-exceeds-so3 : ∀ k → 20 ≤ (5 + k) * (4 + k)
soD-dim-exceeds-so3 k =
  ≤-trans (*-mono-l 4 (≤-add-l 5 {0} {k} z≤n)) (*-mono-r (5 + k) (≤-add-l 4 {0} {k} z≤n))

soD-strictly-larger-than-so3 : ∀ k → 7 ≤ (5 + k) * (4 + k)
soD-strictly-larger-than-so3 k = ≤-trans (≤-add-l 7 {0} {13} z≤n) (soD-dim-exceeds-so3 k)
