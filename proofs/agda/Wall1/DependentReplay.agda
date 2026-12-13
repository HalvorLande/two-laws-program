{-# OPTIONS --safe --without-K #-}

module Wall1.DependentReplay where

-- No cubical primitives, univalence, function extensionality or UIP.
-- Every test is small. The contract quantifying over tests is one level up.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Unit using (⊤; tt)

data ⊥ : Set where

private
  variable
    A B : Set
    x y z : B

infixr 30 _∙_
_∙_ : {a b c : A} → a ≡ b → b ≡ c → a ≡ c
refl ∙ q = q

sym : {a b : A} → a ≡ b → b ≡ a
sym refl = refl

ap : (f : A → B) {a b : A} → a ≡ b → f a ≡ f b
ap f refl = refl

tr : (P : B → Set) → x ≡ y → P x → P y
tr P refl v = v

-- Unannotated means that a continuation has no field explaining how
-- to handle an external recoding. An extension must work at open P.
Run : {B : Set} → B → B → Set₁
Run {B} x y = (P : B → Set) → P x → P y

extract : Run x y → x ≡ y
extract {x = x} r = r (x ≡_) refl

by-path : x ≡ y → Run x y
by-path p P = tr P p

extract-β : (p : x ≡ y) → extract (by-path p) ≡ p
extract-β refl = refl

Natural : {B : Set} {x y : B} → Run x y → Set₁
Natural {B} {x} {y} r =
  (P Q : B → Set) (f : (z : B) → P z → Q z) (v : P x)
    → r Q (f x v) ≡ f y (r P v)

natural : (p : x ≡ y) → Natural (by-path p)
natural refl P Q f v = refl

-- It suffices to commute with evaluations out of the one anchored test.
represented : (r : Run x y) → Natural r →
              (P : _ → Set) (v : P x) → r P v ≡ tr P (extract r) v
represented {x = x} r n P v = n (x ≡_) P (λ _ q → tr P q v) refl

unique : (r : Run x y) (p : x ≡ y) →
         ((P : _ → Set) (v : P x) → r P v ≡ tr P p v) → extract r ≡ p
unique {x = x} r p h = h (x ≡_) refl ∙ extract-β p

chain : Run x y → Run y z → Run x z
chain r s P v = s P (r P v)

append : (p : x ≡ y) (q : y ≡ z) → tr (x ≡_) q p ≡ p ∙ q
append refl refl = refl

compose : (r : Run x y) (s : Run y z) → Natural s →
          extract (chain r s) ≡ extract r ∙ extract s
compose {x = x} r s n =
  represented s n (x ≡_) (extract r) ∙ append (extract r) (extract s)

-- A local criterion for representing exactly a reflexive relation.
-- R may be the equivalences of decoded, marked realizations. Neither
-- a product on R nor an identity type presentation of R is assumed.
module Compare (B : Set) (R : B → B → Set) (unit : (x : B) → R x x) where
  read : {x y : B} → x ≡ y → R x y
  read {x} p = tr (R x) p (unit x)

  record Action : Set₁ where
    field
      run : {x y : B} → R x y → Run x y
      uniform : {x y : B} (r : R x y) → Natural (run r)
      -- One computation test. Moving the empty trace recovers the label.
      trace : {x y : B} (r : R x y) → run r (R x) (unit x) ≡ r
      -- One unit test. Doing nothing leaves the anchored client unchanged.
      idle : (x : B) → extract (run (unit x)) ≡ refl

  record Exact : Set where
    field
      write : {x y : B} → R x y → x ≡ y
      β : {x y : B} (r : R x y) → read (write r) ≡ r
      η : {x y : B} (p : x ≡ y) → write (read p) ≡ p

  exact : Action → Exact
  exact a = record { write = λ r → extract (run r)
                   ; β = λ {x} r →
                       sym (represented (run r) (uniform r) (R x) (unit x)) ∙ trace r
                   ; η = λ { {x} refl → idle x } }
    where open Action a

  executable : Exact → Action
  executable e = record { run = λ r → by-path (write r)
                        ; uniform = λ r → natural (write r)
                        ; trace = β
                        ; idle = λ x → extract-β (write (unit x)) ∙ η refl }
    where open Exact e

  -- The action of a path on comparisons is the canonical composition.
  -- A proposed product is respected if its effect agrees on all clients.
  module Laws (a : Action) where
    open Action a
    open Exact (exact a)

    faithful : {x y : B} {r s : R x y} → write r ≡ write s → r ≡ s
    faithful {r = r} {s} h = sym (β r) ∙ ap read h ∙ β s

    respects : {x y z : B} (r : R x y) (s : R y z) (t : R x z) →
      ((P : B → Set) (v : P x) → run t P v ≡ run s P (run r P v)) →
      write t ≡ write r ∙ write s
    respects {x} r s t h = h (x ≡_) refl ∙ compose (run r) (run s) (uniform s)

-- A distinction with a proof survives every translation carrying its
-- test and both endpoint computations. A retraction is a special case.
module Old (j : A → B) (a b : A) where
  separates : (P : A → Set) → P a → (P b → ⊥) →
              (Q : B → Set) → (P a → Q (j a)) → (Q (j b) → P b) →
              j a ≡ j b → ⊥
  separates P u reject Q enter leave p = reject (leave (tr Q p (enter u)))

  reflects : (back : B → A) → back (j a) ≡ a → back (j b) ≡ b →
             j a ≡ j b → a ≡ b
  reflects back l r p = sym l ∙ ap back p ∙ r

-- Every point admits an external comparison to every point. Even all
-- equipped clients, including all comparison tests, execute coherently.
-- This does not give the dependent replay contract for opaque clients.
module Equipped where
  R : Bool → Bool → Set
  R _ _ = ⊤

  record Client : Set₁ where
    field
      P : Bool → Set
      move : (a b : Bool) → R a b → P a → P b
      identity : (a : Bool) (v : P a) → move a a tt v ≡ v
      product : (a b c : Bool) (v : P a) →
                move b c tt (move a b tt v) ≡ move a c tt v

  constant : Set → Client
  constant X = record { P = λ _ → X
                      ; move = λ _ _ _ v → v
                      ; identity = λ _ _ → refl
                      ; product = λ _ _ _ _ → refl }

  comparison : Bool → Client
  comparison a = constant ⊤

  trace : (a b : Bool) (r : R a b) → Client.move (comparison a) a b r tt ≡ r
  trace _ _ tt = refl

  impossible : Run false true → ⊥
  impossible h = absurd (extract h)
    where
    absurd : false ≡ true → ⊥
    absurd ()
