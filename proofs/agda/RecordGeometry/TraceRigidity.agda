{-# OPTIONS --safe --without-K #-}
-- A finite analogue of the integrated lapse consistency argument.
-- If weighted edge energy vanishes, trace is constant along every
-- path of positive-weight edges. No assumption of global connectivity.
module RecordGeometry.TraceRigidity where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)

data Empty : Set where

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

chain : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
chain refl q = q

left-zero : ∀ a {b} → a + b ≡ zero → a ≡ zero
left-zero zero _ = refl
left-zero (suc n) ()

right-zero : ∀ a {b} → a + b ≡ zero → b ≡ zero
right-zero zero p = p
right-zero (suc n) ()

positive-factor : ∀ w d → (w ≡ zero → Empty) → w * d ≡ zero → d ≡ zero
positive-factor zero d ne eq with ne refl
... | ()
positive-factor (suc w) d ne eq = left-zero d eq

distance : Nat → Nat → Nat
distance zero n = n
distance (suc m) zero = suc m
distance (suc m) (suc n) = distance m n

separate : ∀ m n → distance m n ≡ zero → m ≡ n
separate zero n p = sym p
separate (suc m) zero ()
separate (suc m) (suc n) p rewrite separate m n p = refl

square-zero : ∀ d → d * d ≡ zero → d ≡ zero
square-zero zero p = refl
square-zero (suc d) ()

data Member {A : Set} (e : A) : List A → Set where
  first : ∀ {es} → Member e (e ∷ es)
  later : ∀ {a es} → Member e es → Member e (a ∷ es)

module Network (V E : Set) (start end : E → V) (weight : E → Nat)
               (trace : V → Nat) where

  gap : E → Nat
  gap e = distance (trace (start e)) (trace (end e))

  term : E → Nat
  term e = weight e * (gap e * gap e)

  energy : List E → Nat
  energy [] = zero
  energy (e ∷ es) = term e + energy es

  vanishes : ∀ {e es} → Member e es → energy es ≡ zero → term e ≡ zero
  vanishes {e} first p = left-zero (term e) p
  vanishes (later {a} m) p = vanishes m (right-zero (term a) p)

  data Path (es : List E) : V → V → Set where
    stay : ∀ {x} → Path es x x
    edge : ∀ e → Member e es → (weight e ≡ zero → Empty) →
           Path es (start e) (end e)
    reverse : ∀ {x y} → Path es x y → Path es y x
    join : ∀ {x y z} → Path es x y → Path es y z → Path es x z

  constant : ∀ {es x y} → energy es ≡ zero → Path es x y → trace x ≡ trace y
  constant p stay = refl
  constant p (edge e occurs nonzero) =
    separate (trace (start e)) (trace (end e))
      (square-zero (gap e)
        (positive-factor (weight e) (gap e * gap e) nonzero (vanishes occurs p)))
  constant p (reverse path) = sym (constant p path)
  constant p (join left right) = chain (constant p left) (constant p right)

  obstruction : ∀ {es x y} → Path es x y → (trace x ≡ trace y → Empty) →
                energy es ≡ zero → Empty
  obstruction path ne p = ne (constant p path)

