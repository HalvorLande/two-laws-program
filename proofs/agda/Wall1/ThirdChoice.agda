{-# OPTIONS --safe --without-K #-}

module Wall1.ThirdChoice where

open import Agda.Builtin.Equality using (_≡_; refl)
open import LawV2.SelfContainmentGenerativity
  using (⊥-elim; ¬_; _⊎_; inl; inr; _×_; _,_; sym; trans; cong;
         Iso; iso; iso-to-inj; Injective)
open Iso
open _×_ using (proj₁; proj₂)

private
  paired : {A : Set} {x y u v : A} → x ≡ u → y ≡ v →
           _≡_ {A = A × A} (x , y) (u , v)
  paired refl refl = refl

on-pairs : {A : Set} → (A → A) → A × A → A × A
on-pairs f (a , b) = f a , f b

-- One fixed payload type with three elements. On the diagonal there
-- is no new value. Outside it the complement has exactly one element.
data Three : Set where i j k : Three

third : Three → Three → Three
third i i = i
third i j = k
third i k = j
third j i = k
third j j = j
third j k = i
third k i = j
third k j = i
third k k = k

data Choice : Three → Three → Three → Set where
  same : (a : Three) → Choice a a a
  other : ∀ {a b c} → ¬ (a ≡ b) → ¬ (a ≡ c) → ¬ (b ≡ c) → Choice a b c

chosen : (a b : Three) → Choice a b (third a b)
chosen i i = same i
chosen i j = other (λ ()) (λ ()) (λ ())
chosen i k = other (λ ()) (λ ()) (λ ())
chosen j i = other (λ ()) (λ ()) (λ ())
chosen j j = same j
chosen j k = other (λ ()) (λ ()) (λ ())
chosen k i = other (λ ()) (λ ()) (λ ())
chosen k j = other (λ ()) (λ ()) (λ ())
chosen k k = same k

private
  last-i : ∀ c → ¬ (j ≡ c) → ¬ (k ≡ c) → c ≡ i
  last-i i _ _ = refl
  last-i j p _ = ⊥-elim (p refl)
  last-i k _ q = ⊥-elim (q refl)

  last-j : ∀ c → ¬ (i ≡ c) → ¬ (k ≡ c) → c ≡ j
  last-j i p _ = ⊥-elim (p refl)
  last-j j _ _ = refl
  last-j k _ q = ⊥-elim (q refl)

  last-k : ∀ c → ¬ (i ≡ c) → ¬ (j ≡ c) → c ≡ k
  last-k i p _ = ⊥-elim (p refl)
  last-k j _ q = ⊥-elim (q refl)
  last-k k _ _ = refl

unique : ∀ {a b c} → Choice a b c → c ≡ third a b
unique (same i) = refl
unique (same j) = refl
unique (same k) = refl
unique (other {i} {i} e _ _) = ⊥-elim (e refl)
unique (other {i} {j} _ p q) = last-k _ p q
unique (other {i} {k} _ p q) = last-j _ p q
unique (other {j} {i} _ p q) = last-k _ q p
unique (other {j} {j} e _ _) = ⊥-elim (e refl)
unique (other {j} {k} _ p q) = last-i _ p q
unique (other {k} {i} _ p q) = last-j _ q p
unique (other {k} {j} _ p q) = last-i _ q p
unique (other {k} {k} e _ _) = ⊥-elim (e refl)

rename : (π : Iso Three Three) → ∀ {a b c} →
         Choice a b c → Choice (to π a) (to π b) (to π c)
rename π (same a) = same (to π a)
rename π (other e p q) = other (λ r → e (iso-to-inj π r))
  (λ r → p (iso-to-inj π r)) (λ r → q (iso-to-inj π r))

equivariant : (π : Iso Three Three) (a b : Three) →
              to π (third a b) ≡ third (to π a) (to π b)
equivariant π a b = unique (rename π (chosen a b))

move : Three × Three → Three × Three
move (a , b) = b , third a b

keeps-overlap : (z : Three × Three) → proj₁ (move z) ≡ proj₂ z
keeps-overlap _ = refl

diagonal : (a : Three) → move (a , a) ≡ (a , a)
diagonal a = paired refl (sym (unique (same a)))

commutes : (π : Iso Three Three) (z : Three × Three) →
           on-pairs (to π) (move z) ≡ move (on-pairs (to π) z)
commutes π (a , b) = paired refl (equivariant π a b)

rotate : ∀ {a b c} → Choice a b c → Choice b c a
rotate (same a) = same a
rotate (other e p q) = other q (λ r → e (sym r)) (λ r → p (sym r))

-- The return around a triangle is trivial on EVERY payload, including
-- nonconstant pairs. Inverting one edge takes two forward applications.
triangle : (z : Three × Three) → move (move (move z)) ≡ z
triangle (a , b) = paired h (trans (cong (third (third a b)) h)
  (sym (unique (rotate (rotate (chosen a b))))))
  where
  h = sym (unique (rotate (chosen a b)))

bridge : Iso (Three × Three) (Three × Three)
bridge = iso move (λ z → move (move z)) triangle triangle

once : ¬ (move (i , j) ≡ (i , j))
once ()

twice : ¬ (move (move (i , j)) ≡ (i , j))
twice ()

different : ¬ (move (i , j) ≡ (j , i))
different ()

-- Contract the unused third value onto the first while fixing both
-- inputs. Equivariance cannot test this map, as it is not invertible.
contract : Three → Three
contract i = i
contract j = j
contract k = i

fails : ¬ (on-pairs contract (move (i , j)) ≡ move (on-pairs contract (i , j)))
fails ()

-- Reading the missing input from the *output* pair has exactly the
-- same obstruction. In the original input (a,b), b was shared.
readback : (z : Three × Three) → proj₁ (from bridge z) ≡ third (proj₁ z) (proj₂ z)
readback _ = refl

readback-fails : ¬ (contract (proj₁ (from bridge (i , j))) ≡
                    proj₁ (from bridge (on-pairs contract (i , j))))
readback-fails ()

-- A general limit of the example. If the only values fixed by every
-- stabilizer of the given ordered pair are among its two inputs, a
-- permutation-equivariant update has no third choice. The premise is
-- imposed also for repeated inputs, which forces the diagonal law.
module Stabilizers {A : Set} (read : A → A → A)
                   (natural : (π : Iso A A) (a b : A) →
                     to π (read a b) ≡ read (to π a) (to π b)) where
  update : A × A → A × A
  update (a , b) = b , read a b

  Fixed : A → A → A → Set
  Fixed a b z = (π : Iso A A) → to π a ≡ a → to π b ≡ b → to π z ≡ z

  stays : ∀ a b → Fixed a b (read a b)
  stays a b π p q = trans (natural π a b)
    (trans (cong (λ t → read t (to π b)) p) (cong (read a) q))

  Supported : Set
  Supported = (a b z : A) → Fixed a b z → (z ≡ a) ⊎ (z ≡ b)

  diagonal-fixed : Supported → ∀ a → read a a ≡ a
  diagonal-fixed support a with support a a _ (stays a a)
  ... | inl p = p
  ... | inr p = p

  forced : Supported → Injective update → ∀ a b → read a b ≡ a
  forced support lossless a b with support a b _ (stays a b)
  ... | inl p = p
  ... | inr q = trans q (sym (cong proj₁ (lossless {a , b} {b , b}
      (paired refl (trans q (sym (diagonal-fixed support b)))))))

module Exceptional = Stabilizers third equivariant

-- On this three-element type the complement really is fixed by
-- the two-input stabilizer. Thus the sufficient criterion fails.
outside : ¬ Exceptional.Supported
outside support with support i j k (Exceptional.stays i j)
... | inl ()
... | inr ()

-- Exact classification on Three. Equivariance carries the choice at
-- one distinct pair to all distinct pairs. The stabilizer of one input
-- fixes its diagonal, and losslessness excludes copying the shared port.
private
  turn : Iso Three Three
  to turn i = j
  to turn j = k
  to turn k = i
  from turn i = k
  from turn j = i
  from turn k = j
  to-from turn i = refl
  to-from turn j = refl
  to-from turn k = refl
  from-to turn i = refl
  from-to turn j = refl
  from-to turn k = refl

  reflect : Iso Three Three
  to reflect i = i
  to reflect j = k
  to reflect k = j
  from reflect = to reflect
  to-from reflect i = refl
  to-from reflect j = refl
  to-from reflect k = refl
  from-to reflect = to-from reflect

module Classify (read : Three → Three → Three)
                (law : (π : Iso Three Three) (a b : Three) →
                   to π (read a b) ≡ read (to π a) (to π b))
                (lossless : Injective (Stabilizers.update read law)) where
  diagonal-i : read i i ≡ i
  diagonal-i with read i i | law reflect i i
  ... | i | _ = refl
  ... | j | ()
  ... | k | ()

  diagonal-j : read j j ≡ j
  diagonal-j = trans (sym (law turn i i)) (cong (to turn) diagonal-i)

  module Propagate (candidate : Three → Three → Three)
                   (cov : (π : Iso Three Three) (a b : Three) →
                     to π (candidate a b) ≡ candidate (to π a) (to π b))
                   (d : candidate i i ≡ i) (p : read i j ≡ candidate i j) where
    P : Three → Three → Set
    P a b = read a b ≡ candidate a b

    step : (π : Iso Three Three) (a b : Three) → P a b → P (to π a) (to π b)
    step π a b h = trans (sym (law π a b)) (trans (cong (to π) h) (cov π a b))

    all : ∀ a b → P a b
    all i i = trans diagonal-i (sym d)
    all j j = step turn i i (trans diagonal-i (sym d))
    all k k = step turn j j (step turn i i (trans diagonal-i (sym d)))
    all i j = p
    all j k = step turn i j p
    all k i = step turn j k (step turn i j p)
    all i k = step reflect i j p
    all j i = step turn i k (step reflect i j p)
    all k j = step turn j i (step turn i k (step reflect i j p))

  cannot-copy : ¬ (read i j ≡ j)
  cannot-copy e with lossless {i , j} {j , j} (paired refl (trans e (sym diagonal-j)))
  ... | ()

  result : (∀ a b → read a b ≡ a) ⊎ (∀ a b → read a b ≡ third a b)
  result with read i j in eq
  ... | i = inl (Propagate.all (λ a b → a) (λ _ _ _ → refl) refl eq)
  ... | j = ⊥-elim (cannot-copy eq)
  ... | k = inr (Propagate.all third equivariant refl eq)
