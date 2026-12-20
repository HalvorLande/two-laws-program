{-# OPTIONS --safe --without-K #-}
module StreamA.SharedMedium where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)

data Void : Set where
sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl
trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl p = p
cong : ∀ {A B : Set} (f : A → B) {x y} → x ≡ y → f x ≡ f y
cong f refl = refl

-- At the input (x,c x), flipping both sources just exchanges them.
-- The wire is a common broadcast, unchanged by exchanging the users.
obstruction : ∀ {X M : Set} (c : X → X) (d : M → M) (send : X → X → M) →
  (∀ x → c (c x) ≡ x) → (∀ m → m ≡ d m → Void) →
  (∀ x y → send x y ≡ send y x) →
  (∀ x y → send (c x) (c y) ≡ d (send x y)) → X → Void
obstruction c d send inv free anon nat x = free (send x (c x))
  (trans (anon x (c x)) (trans (sym (cong (send (c x)) (inv x))) (nat x (c x))))

neg : Bool → Bool
neg false = true
neg true = false

xor : Bool → Bool → Bool
xor false b = b
xor true b = neg b

undo : ∀ a b → xor a (xor a b) ≡ b
undo false b = refl
undo true false = refl
undo true true = refl

comm : ∀ a b → xor a b ≡ xor b a
comm false false = refl
comm false true = refl
comm true false = refl
comm true true = refl

both : ∀ a b → xor (neg a) (neg b) ≡ xor a b
both false false = refl
both false true = refl
both true false = refl
both true true = refl

first : ∀ a b → xor (neg a) b ≡ neg (xor a b)
first false b = refl
first true false = refl
first true true = refl

-- Two simultaneous fresh bits per user. Each decoder retains its own word.
data Pair : Set where
  pair : Bool → Bool → Pair

flip : Pair → Pair
flip (pair a b) = pair (neg a) (neg b)

h k : Pair → Pair
h (pair a b) = pair a (xor a b)
k (pair a b) = pair (xor b a) b

h2 : ∀ x → h (h x) ≡ x
h2 (pair a b) rewrite undo a b = refl
k2 : ∀ x → k (k x) ≡ x
k2 (pair a b) rewrite undo b a = refl

mix : Pair → Pair → Pair
mix (pair a b) (pair u v) = pair (xor a u) (xor v b)

left : ∀ x y → mix x (mix x y) ≡ y
left (pair a b) (pair u v) rewrite comm v b | comm (xor b v) b | undo a u | undo b v = refl

right : ∀ x y → mix (mix x y) y ≡ x
right (pair a b) (pair u v) rewrite comm a u | comm (xor u a) u | undo u a | undo v b = refl

send2 : Pair → Pair → Pair
send2 x y = mix (h x) (k y)

readY : ∀ x y → k (mix (h x) (send2 x y)) ≡ y
readY x y rewrite left (h x) (k y) = k2 y

readX : ∀ x y → h (mix (send2 x y) (k y)) ≡ x
readX x y rewrite right (h x) (k y) = h2 x

equivariant : ∀ x y → send2 (flip x) (flip y) ≡ flip (send2 x y)
equivariant (pair a b) (pair u v) rewrite both a b | both v u
  | first a (xor v u) | first v (xor a b) = refl
