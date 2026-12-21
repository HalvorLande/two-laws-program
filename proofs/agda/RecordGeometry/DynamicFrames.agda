{-# OPTIONS --safe --without-K #-}

-- A29: pointwise semantic transport, without function extensionality.
-- The arriving operation is arbitrary. Its type models total, deterministic
-- state semantics with no other observable inputs or effects.
module RecordGeometry.DynamicFrames (S : Set) where

open import Agda.Builtin.Equality using (_≡_; refl)

sym : ∀ {a b : S} → a ≡ b → b ≡ a
sym refl = refl

trans : ∀ {a b c : S} → a ≡ b → b ≡ c → a ≡ c
trans refl bc = bc

Op : Set
Op = S → S

_≈_ : Op → Op → Set
f ≈ g = ∀ x → f x ≡ g x

cong : (f : Op) {a b : S} → a ≡ b → f a ≡ f b
cong f refl = refl

_∘_ : Op → Op → Op
(f ∘ g) s = f (g s)
infixr 8 _∘_
infix 4 _≈_

record Frame : Set where
  constructor frame
  field
    out back : Op
    cancel : ∀ x → back (out x) ≡ x
    restore : ∀ y → out (back y) ≡ y

open Frame

identity : Frame
identity = frame (λ x → x) (λ x → x) (λ _ → refl) (λ _ → refl)

inverse : Frame → Frame
inverse p = frame (back p) (out p) (restore p) (cancel p)

lift : Frame → Op → Op
lift p f = out p ∘ f ∘ back p

-- A caller and a private implementation must agree at every translated input.
Law : Frame → Op → Op → Set
Law p f g = ∀ x → g (out p x) ≡ out p (f x)

enforce : ∀ p f → Law p f (lift p f)
enforce p f x rewrite cancel p x = refl

unique : ∀ p f g → Law p f g → g ≈ lift p f
unique p f g law y = trans (cong g (sym (restore p y))) (law (back p y))

compose : ∀ p f g → (lift p g ∘ lift p f) ≈ lift p (g ∘ f)
compose p f g x rewrite cancel p (f (back p x)) = refl

-- If an executable proposes a different answer at each frame, use only
-- its canonical row. This implements covariance, it does not test the rows.
project : (Frame → Op) → Frame → Op
project table p = lift p (table identity)

faithful : ∀ (table : Frame → Op) →
  (∀ p → Law p (table identity) (table p)) →
  ∀ p → table p ≈ project table p
faithful table laws p = unique p (table identity) (table p) (laws p)

-- A higher-order client may use an incoming operation, but cannot inspect
-- its syntax or otherwise distinguish pointwise equal implementations.
Client : Set
Client = Op → Op

Respects : Client → Set
Respects t = ∀ f g → f ≈ g → t f ≈ t g

wrap : Frame → Client → Client
wrap p t g = lift p (t (lift (inverse p) g))

unframe : ∀ p f → lift (inverse p) (lift p f) ≈ f
unframe p f x rewrite cancel p x | cancel p (f x) = refl

higher : ∀ p t → Respects t → ∀ f → wrap p t (lift p f) ≈ lift p (t f)
higher p t ok f y = cong (out p)
  (ok (lift (inverse p) (lift p f)) f (unframe p f) (back p y))

-- Exact reusable-frame quotient for ANY family of future operations.
-- p and q need the same advice iff q^-1 p commutes with every member.
module Advice {I : Set} (rule : I → Op) where
  Same : Frame → Frame → Set
  Same p q = ∀ i → lift p (rule i) ≈ lift q (rule i)

  Commutes : Frame → Frame → Set
  Commutes p q = ∀ i →
    ((back q ∘ out p) ∘ rule i) ≈ (rule i ∘ (back q ∘ out p))

  necessary : ∀ p q → Same p q → Commutes p q
  necessary p q same i x = trans
    (cong (back q) (trans (sym (enforce p (rule i) x)) (same i (out p x))))
    (cancel q (rule i (back q (out p x))))

  sufficient : ∀ p q → Commutes p q → Same p q
  sufficient p q comm i y = sym (unique p (rule i) (lift q (rule i)) law y)
    where
    law : Law p (rule i) (lift q (rule i))
    law x = trans (cong (out q) (sym (comm i x))) (restore q (out p (rule i x)))

