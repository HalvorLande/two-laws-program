{-# OPTIONS --safe --without-K #-}

-- Paper 0, Necessity. Four valid one-place experiments cannot be
-- distinguished by any single nonempty subset of their two labels.
module SelectionDepth.ReportBound where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import SelectionDepth.RegisterTests using
  (Finite; here; there; Test; Report; Laws; module Reconstruction)

data Empty : Set where

private
  cong : {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
  cong f refl = refl

  sym : {A : Set} {x y : A} → x ≡ y → y ≡ x
  sym refl = refl

  infixr 2 _∙_
  _∙_ : {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
  refl ∙ q = q

  _≢_ : {A : Set} → A → A → Set
  x ≢ y = x ≡ y → Empty

data Fin : Nat → Set where
  z : ∀ {n} → Fin (suc n)
  s : ∀ {n} → Fin n → Fin (suc n)

Injective : {A B : Set} → (A → B) → Set
Injective f = ∀ x y → f x ≡ f y → x ≡ y

-- Delete the first input and its image. Reinsertion shows that the
-- remaining inputs still have distinct images in the smaller codomain.
private
  remove : ∀ {n} (i j : Fin (suc n)) → i ≢ j → Fin n
  remove z z p with p refl
  ... | ()
  remove z (s j) p = j
  remove {suc n} (s i) z p = z
  remove {suc n} (s i) (s j) p = s (remove i j (λ q → p (cong s q)))

  insert : ∀ {n} → Fin (suc n) → Fin n → Fin (suc n)
  insert z j = s j
  insert (s i) z = z
  insert (s i) (s j) = s (insert i j)

  recover : ∀ {n} (i j : Fin (suc n)) (p : i ≢ j) → insert i (remove i j p) ≡ j
  recover z z p with p refl
  ... | ()
  recover z (s j) p = refl
  recover {suc n} (s i) z p = refl
  recover {suc n} (s i) (s j) p = cong s (recover i j (λ q → p (cong s q)))

  strip : ∀ {n} {x y : Fin n} → s x ≡ s y → x ≡ y
  strip refl = refl

  distinct : ∀ {n} {x : Fin n} → z ≢ s x
  distinct ()

pigeonhole : (n : Nat) (f : Fin (suc n) → Fin n) → Injective f → Empty
pigeonhole zero f inj = f-empty (f z)
  where
  f-empty : Fin zero → Empty
  f-empty ()
pigeonhole (suc n) f inj = pigeonhole n g smaller
  where
  different : ∀ x → f z ≢ f (s x)
  different x p = distinct (inj z (s x) p)

  g : Fin (suc n) → Fin n
  g x = remove (f z) (f (s x)) (different x)

  undo : ∀ x → insert (f z) (g x) ≡ f (s x)
  undo x = recover (f z) (f (s x)) (different x)

  smaller : Injective g
  smaller x y p = strip (inj (s x) (s y)
    (sym (undo x) ∙ cong (insert (f z)) p ∙ undo y))

data Label : Set where
  c e : Label

single : Label → Test Label
single c c = true
single e e = true
single _ _ = false

labels : Finite Label
labels = record
  { values = c ∷ e ∷ []
  ; covers = λ where c → here ; e → there here
  ; atom = single
  ; self = λ where c → refl ; e → refl
  ; exact = λ where c c _ → refl ; e e _ → refl ; c e () ; e c ()
  }

open Reconstruction labels using (meets; converse; atomic)

-- The three codes are {c}, {e}, {c,e}. In the lower bound we even
-- allow the encoder to choose a code containing an impossible label.
Code Row : Set
Code = Fin 3
Row = Fin 4

subset : Code → Test Label
subset z x = single x c
subset (s z) x = single x e
subset (s (s z)) = λ _ → true

-- Every nonempty Boolean predicate on the labels has such a code.
exhaust : (S : Test Label) → (a : Label) → S a ≡ true →
          Σ Code (λ k → ∀ x → subset k x ≡ S x)
exhaust S c p with S e in q
... | true  = s (s z) , λ where c → sym p ; e → sym q
... | false = z , λ where c → sym p ; e → sym q
exhaust S e p with S c in q
... | true  = s (s z) , λ where c → sym q ; e → sym p
... | false = s z , λ where c → sym q ; e → sym p

possible : Row → Code
possible z = z
possible (s z) = s z
possible (s (s _)) = s (s z)

actual : Row → Label
actual z = c
actual (s z) = e
actual (s (s z)) = c
actual (s (s (s z))) = e

valid : ∀ r → subset (possible r) (actual r) ≡ true
valid z = refl
valid (s z) = refl
valid (s (s _)) = refl

can did : Row → Report Label
can r = meets (subset (possible r))
did r U = U (actual r)

legal : ∀ r → Laws (can r) (did r)
legal r = converse (subset (possible r)) (actual r) (valid r)

-- Three singleton questions separate the four profiles.
identify : Bool → Bool → Bool → Row
identify false _ _ = s z
identify true false _ = z
identify true true true = s (s z)
identify true true false = s (s (s z))

separate : ∀ r → identify (can r (single c)) (can r (single e)) (did r (single c)) ≡ r
separate z = refl
separate (s z) = refl
separate (s (s z)) = refl
separate (s (s (s z))) = refl

no-injection : (encode : Row → Code) → Injective encode → Empty
no-injection = pigeonhole 3

-- The two decoders can be arbitrary functions of the received code.
one-impossible : (encode : Row → Code) (C R : Code → Report Label) →
                 (∀ r U → C (encode r) U ≡ can r U) →
                 (∀ r U → R (encode r) U ≡ did r U) → Empty
one-impossible encode C R answers records = no-injection encode
  (λ x y p → sym (inverse x) ∙ cong read p ∙ inverse y)
  where
  read : Code → Row
  read k = identify (C k (single c)) (C k (single e)) (R k (single c))

  inverse : ∀ r → read (encode r) ≡ r
  inverse r rewrite answers r (single c) | answers r (single e) | records r (single c)
    = separate r

-- The two reports are the possible entries and the singleton actually
-- written. A reader can use the same intersection test on either.
singleton-code : Label → Code
singleton-code c = z
singleton-code e = s z

read-subset : Code → Report Label
read-subset k = meets (subset k)

two-can : ∀ r U → read-subset (possible r) U ≡ can r U
two-can r U = refl

two-did : ∀ r U → read-subset (singleton-code (actual r)) U ≡ did r U
two-did r U = singleton-hits (actual r)
  where
  singleton-hits : ∀ x → read-subset (singleton-code x) U ≡ U x
  singleton-hits c = sym (atomic (Laws.settled (legal z)) U)
  singleton-hits e = sym (atomic (Laws.settled (legal (s z))) U)
