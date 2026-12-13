{-# OPTIONS --safe --without-K #-}

module Wall1.ReverseOrder where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import LawV2.SelfContainmentGenerativity
  using (⊥; ⊥-elim; _≤_; _<_; z≤n; s≤s; ≤-refl; ≤-trans)

-- Upper bound after first-order template expansion. A call stores
-- (motive,scrutinee) on the left and the base on the right.
data Tag : Set where
  rigid call : Tag

data Tree (X : Set) : Set where
  v : X → Tree X
  node : Tag → Tree X → Tree X → Tree X

private
  variable
    X Y : Set
    a b c d : Tree X
    k : Tag
    m n : Nat

infix 4 _⇒_
data _⇒_ {X : Set} : Tree X → Tree X → Set where
  stay : {x : Tree X} → x ⇒ x
  cut : {x y z : Tree X} → x ⇒ y → y ⇒ z → x ⇒ z
  under : {x y z u : Tree X} {t : Tag} →
          x ⇒ y → z ⇒ u → node t x z ⇒ node t y u
  drop : {x y : Tree X} → node call x y ⇒ y

plug : (X → Tree Y) → Tree X → Tree Y
plug f (v x) = f x
plug f (node t x y) = node t (plug f x) (plug f y)

-- Includes weakening. Both endpoints use the same substitution.
specialize : (f : X → Tree Y) → {x y : Tree X} → x ⇒ y → plug f x ⇒ plug f y
specialize f stay = stay
specialize f (cut p q) = cut (specialize f p) (specialize f q)
specialize f (under p q) = under (specialize f p) (specialize f q)
specialize f drop = drop

-- An arbitrary simultaneous list of changing inputs in a fixed template.
template : (f g : X → Tree Y) → (∀ i → f i ⇒ g i) →
           (e : Tree X) → plug f e ⇒ plug g e
template f g h (v x) = h x
template f g h (node t x y) = under (template f g h x) (template f g h y)

size : Tree X → Nat
size (v _) = 1
size (node _ x y) = suc (size x + size y)

inc : n ≤ suc n
inc {zero} = z≤n
inc {suc n} = s≤s inc

pad : (m n : Nat) → n ≤ m + n
pad zero n = ≤-refl
pad (suc m) n = ≤-trans (pad m n) inc

left : m ≤ n → (j : Nat) → m + j ≤ n + j
left {n = n} z≤n j = pad n j
left (s≤s p) j = s≤s (left p j)

right : (j : Nat) → m < n → (j + m) < (j + n)
right zero p = p
right (suc j) p = s≤s (right j p)

absurd : n < n → ⊥
absurd {suc n} (s≤s p) = absurd p

data Change {X : Set} (x : Tree X) : Tree X → Set where
  same : Change x x
  less : {y : Tree X} → size y < size x → Change x y

bound : Change a b → size b ≤ size a
bound same = ≤-refl
bound (less p) = ≤-trans inc p

combine : Change a b → Change c d → Change (node k a c) (node k b d)
combine same same = same
combine {a = a} same (less q) = less (s≤s (right (size a) q))
combine {d = d} (less p) same = less (s≤s (left p (size d)))
combine {a = a} {d = d} (less p) (less q) =
  less (s≤s (≤-trans (left p (size d)) (≤-trans inc (right (size a) q))))

chain : Change a b → Change b c → Change a c
chain same q = q
chain (less p) q = less (≤-trans (s≤s (bound q)) p)

progress : a ⇒ b → Change a b
progress stay = same
progress (cut p q) = chain (progress p) (progress q)
progress (under p q) = combine (progress p) (progress q)
progress (drop {x} {y}) = less (s≤s (pad (size x) (size y)))

mutual-equality : a ⇒ b → b ⇒ a → a ≡ b
mutual-equality p q with progress p
... | same = refl
... | less r = ⊥-elim (absurd (≤-trans r (bound (progress q))))

-- After specialization, inspect exactly which inputs the template reads.
data Reads {X : Set} (i : X) : Tree X → Set where
  hit : Reads i (v i)
  lhs : {x y : Tree X} {t : Tag} → Reads i x → Reads i (node t x y)
  rhs : {x y : Tree X} {t : Tag} → Reads i y → Reads i (node t x y)

reflect : (f g : X → Tree Y) → {i : X} {e : Tree X} →
          Reads i e → plug f e ≡ plug g e → f i ≡ g i
reflect f g hit p = p
reflect f g (lhs r) p = reflect f g r (first p)
  where
  first : ∀ {j} → node k a c ≡ node j b d → a ≡ b
  first refl = refl
reflect f g (rhs r) p = reflect f g r (second p)
  where
  second : ∀ {j} → node k a c ≡ node j b d → c ≡ d
  second refl = refl

necessary : (f g : X → Tree Y) → (∀ i → f i ⇒ g i) →
            {e : Tree X} → plug g e ⇒ plug f e → ∀ i → Reads i e → f i ≡ g i
necessary f g h {e} rev i r =
  reflect f g r (mutual-equality (template f g h e) rev)

sufficient : (f g : X → Tree Y) → (e : Tree X) →
             (∀ i → Reads i e → f i ≡ g i) → plug g e ⇒ plug f e
sufficient f g (v i) h rewrite h i hit = stay
sufficient f g (node t x y) h =
  under (sufficient f g x (λ i r → h i (lhs r)))
        (sufficient f g y (λ i r → h i (rhs r)))

-- Fresh family, arbitrary base and call data.
no-return : node rigid d b ⇒ node rigid d (node call a b) → ⊥
no-return {d = d} {b = b} {a = a} p =
  absurd (≤-trans (s≤s (right (size d) (s≤s (pad (size a) (size b)))))
                  (bound (progress p)))
