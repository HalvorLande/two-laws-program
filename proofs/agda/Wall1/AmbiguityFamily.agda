{-# OPTIONS --safe --without-K #-}

-- One operation can hide arbitrarily many different intermediate
-- arguments behind one pair of equal endpoint images, after erasure.
module Wall1.AmbiguityFamily where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _-_)
open import LawV2.SelfContainmentGenerativity using
  (fzero; _≤_; z≤n; s≤s; cong; sym; trans)
open import Wall1.OpenNormalization

u x y : Term 1
u = ask fzero star star
x = ask fzero star u
y = ask fzero u u

Y : Nat → Term zero
Y zero = z
Y (suc i) = R (Y i) (Y i)

-- Each selector body ignores its first argument. The second is b.
D : Nat → Body zero
D zero = second
D (suc j) = rec (D j) (D j)

E : Nat → Nat → Body zero
E i zero = embed (Y i)
E i (suc j) = rec (E i j) (D j)

sigma : Nat → Nat → Sub 1 zero
sigma n i = images star (λ _ → E i (n - i))

private
  d-point : ∀ j → apply (D j) star star ≈ star
  d-point zero = same
  d-point (suc j) = join (under (d-point j) (d-point j)) (beta star)

  e-point : ∀ i j → apply (E i j) star star ≈ Y i
  e-point i zero = identical (embedded (Y i) star star)
  e-point i (suc j) = join (under (e-point i j) (d-point j)) (beta (Y i))

  d-rise : ∀ i j a b → b ≈ Y i → apply (D j) a b ≈ Y (j + i)
  d-rise i zero a b h = h
  d-rise i (suc j) a b h = under (d-rise i j a b h) (d-rise i j a b h)

  e-rise : ∀ i j a b → b ≈ Y i → apply (E i j) a b ≈ Y (j + i)
  e-rise i zero a b h = identical (embedded (Y i) a b)
  e-rise i (suc j) a b h = under (e-rise i j a b h) (d-rise i j a b h)

  add-step : ∀ n i → n + suc i ≡ suc (n + i)
  add-step zero i = refl
  add-step (suc n) i = cong suc (add-step n i)

  recover : ∀ n i → i ≤ n → (n - i) + i ≡ n
  recover zero zero z≤n = refl
  recover (suc n) zero z≤n = cong suc (recover n zero z≤n)
  recover (suc n) (suc i) (s≤s h) =
    trans (add-step (n - i) i) (cong suc (recover n i h))

seed : ∀ n i → i ≤ n → sub (sigma n i) u ≈ Y i
seed n i _ = e-point i (n - i)

private
  endpoint : ∀ n i → i ≤ n → ∀ a →
             apply (E i (n - i)) a (sub (sigma n i) u) ≈ Y n
  endpoint n i h a = join
    (e-rise i (n - i) a (sub (sigma n i) u) (seed n i h))
    (identical (cong Y (recover n i h)))

left : ∀ n i → i ≤ n → sub (sigma n i) x ≈ Y n
left n i h = endpoint n i h star

right : ∀ n i → i ≤ n → sub (sigma n i) y ≈ Y n
right n i h = endpoint n i h (sub (sigma n i) u)

private
  normal : ∀ i → nf (Y i) ≡ Y i
  normal zero = refl
  normal (suc zero) = refl
  normal (suc (suc i)) rewrite normal (suc i) = refl

  depth : Term zero → Nat
  depth star = zero
  depth z = zero
  depth (R a _) = suc (depth a)

  reads : ∀ i → depth (Y i) ≡ i
  reads zero = refl
  reads (suc i) = cong suc (reads i)

distinct : ∀ i j → Y i ≈ Y j → i ≡ j
distinct i j h = trans (sym (reads i)) (trans (cong depth
    (trans (sym (normal i)) (trans (sound h) (normal j)))) (reads j))
