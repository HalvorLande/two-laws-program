{-# OPTIONS --safe --without-K #-}
module StreamA.ActivationBoundary where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import LawV2.SelfContainmentGenerativity
  using (⊥; ¬_; _≤_; z≤n; s≤s; ≤-refl; trans; cong)
open import Wall1.FlatHistory
open import Wall1.FlatSelection using (Policy; module Stage; single)
open import Wall1.FlatIndependence using (History; independence; flash; Step; step)

Bits = Nat → Bool

-- Keep any finite past, then follow an arbitrary continuation.
splice : Nat → Bits → Bits → Bits
splice zero f g i = g i
splice (suc n) f g zero = f zero
splice (suc n) f g (suc i) = splice n (λ j → f (suc j)) g i

old : ∀ n f g i → suc i ≤ n → splice n f g i ≡ f i
old (suc n) f g zero _ = refl
old (suc n) f g (suc i) (s≤s p) = old n (λ j → f (suc j)) g i p

tail : ∀ n f g i → splice n f g (n + i) ≡ g i
tail zero f g i = refl
tail (suc n) f g i = tail n (λ j → f (suc j)) g i

lower : ∀ {x y} → suc x ≤ y → x ≤ y
lower {zero} _ = z≤n
lower {suc x} (s≤s q) = s≤s (lower q)

prefix-state : ∀ n f g k → k ≤ n → path (splice n f g) k ≡ path f k
prefix-state n f g zero _ = refl
prefix-state n f g (suc k) p rewrite prefix-state n f g k (lower p)
                                   | old n f g k p = refl

-- Both policies evaluate the same predecessor. Every continuation
-- starts with its chosen seal licensed, among all finite rivals.
licensed : ∀ n f (g : Bits) p →
  Stage.Eligible (path f n) p (single (issue (path f n) (g 0)))
licensed n f g p = Stage.winner (path f n) p (g 0)

fork : ∀ n f g → History (splice n f g)
fork n f g = independence (splice n f g)

-- An actual Step, including permanent choice, strict growth and replay.
first : ∀ n f g → splice n f g n ≡ g 0
first zero _ _ = refl
first (suc n) f g = first n (λ j → f (suc j)) g

branch : ∀ n f g →
  Step (path f n) (g 0) (path (splice n f g) (suc n))
branch n f g rewrite prefix-state n f g n ≤-refl | first n f g = step (path f n) (g 0)

dark : Bits
dark i = false

alternating : Bits
alternating zero = true
alternating (suc zero) = false
alternating (suc (suc i)) = alternating i

lamp : Bits → Nat → Bool
lamp f i = flash (issue (path f i) (f i))

no-light : ∀ n f i → lamp (splice n f dark) (n + i) ≡ false
no-light n f i rewrite tail n f dark i with path (splice n f dark) (n + i)
... | state h c with head c
...   | false = refl
...   | true = refl

bit : Bool → Nat
bit false = 0
bit true = 1

-- Fresh true writes in the next 2*k positions, at any cut.
pairs : Bits → Nat → Nat
pairs f zero = 0
pairs f (suc k) = bit (f 0) + (bit (f 1) + pairs (λ i → f (suc (suc i))) k)

hits : Bits → Nat → Nat → Nat
hits f n k = pairs (λ i → f (n + i)) k

equal-pairs : ∀ h g k → (∀ i → h i ≡ g i) → pairs h k ≡ pairs g k
equal-pairs h g zero e = refl
equal-pairs h g (suc k) e rewrite e 0 | e 1 =
  cong (λ x → bit (g 0) + (bit (g 1) + x))
    (equal-pairs (λ i → h (suc (suc i))) (λ i → g (suc (suc i))) k
       (λ i → e (suc (suc i))))

count-tail : ∀ n f g k → hits (splice n f g) n k ≡ pairs g k
count-tail n f g k = equal-pairs (λ i → splice n f g (n + i)) g k (tail n f g)

zeros : ∀ n f k → hits (splice n f dark) n k ≡ 0
zeros n f k = trans (count-tail n f dark k) (none k)
  where
  none : ∀ j → pairs dark j ≡ 0
  none zero = refl
  none (suc j) = none j

half : ∀ n f k → hits (splice n f alternating) n k ≡ k
half n f k = trans (count-tail n f alternating k) (evens k)
  where
  evens : ∀ j → pairs alternating j ≡ j
  evens zero = refl
  evens (suc j) = cong suc (evens j)

-- Exact backward pricing on a finite binary avoidance tree.
open import Agda.Builtin.Nat using (_*_)
open import LawV2.SelfContainmentGenerativity using (sym)

data Batch : Nat → Nat → Nat → Nat → Set where
  live : ∀ b → Batch 0 1 b b
  hit : ∀ b → Batch 0 0 b 0
  node : ∀ {k a b face x y u} → Batch k a face x → Batch k b face y →
         x + y ≡ u + u → Batch (suc k) (a + b) face u

width : Nat → Nat
width zero = 1
width (suc n) = width n + width n

private
  assoc : ∀ a b c → (a + b) + c ≡ a + (b + c)
  assoc zero b c = refl
  assoc (suc a) b c = cong suc (assoc a b c)
  carry : ∀ x y → x + suc y ≡ suc (x + y)
  carry zero y = refl
  carry (suc x) y = cong suc (carry x y)
  swap : ∀ a b c → a + (b + c) ≡ b + (a + c)
  swap zero b c = refl
  swap (suc a) b c rewrite swap a b c | carry b (a + c) = refl
  dist : ∀ n x y → n * (x + y) ≡ n * x + n * y
  dist zero x y = refl
  dist (suc n) x y rewrite dist n x y | assoc x y (n * x + n * y)
                        | swap y (n * x) (n * y) | assoc x (n * x) (y + n * y) = refl
  collect : ∀ a b x → (a + b) * x ≡ a * x + b * x
  collect zero b x = refl
  collect (suc a) b x rewrite collect a b x | assoc x (a * x) (b * x) = refl

price : ∀ {k a face u} → Batch k a face u → width k * u ≡ a * face
price (live b) = refl
price (hit b) = refl
price (node {k} {a} {b} {face} {x} {y} {u} l r fair)
  rewrite collect (width k) (width k) u | collect a b face =
    trans (sym (dist (width k) u u))
      (trans (cong (λ z → width k * z) (sym fair)) stepEq)
  where
  stepEq : width k * (x + y) ≡ a * face + b * face
  stepEq rewrite dist (width k) x y | price l | price r = refl
