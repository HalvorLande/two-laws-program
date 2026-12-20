{-# OPTIONS --safe --without-K #-}
module StreamA.RoundCut where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.List using (List; []; _∷_)
open import LawV2.SelfContainmentGenerativity using (cong; trans; sym)
open import StreamA.ShellBalance using (left; right; mix; assoc; comm; unit)

-- Finite version of averaging a linear response over rotated inputs.
-- Each entry is an arbitrary symmetry. The codomain must allow cancellation
-- of the corresponding positive repeat count, as real numbers do.
module Orbit {V W G : Set} (v0 : V) (w0 : W)
             (join : V → V → V) (plus : W → W → W)
             (act : G → V → V) (read : V → W)
             (linear : ∀ x y → read (join x y) ≡ plus (read x) (read y))
             (neutral : read v0 ≡ w0)
             (invariant : ∀ g x → read (act g x) ≡ read x) where
  orbit : List G → V → V
  orbit [] x = v0
  orbit (g ∷ gs) x = join (act g x) (orbit gs x)

  copies : List G → W → W
  copies [] w = w0
  copies (g ∷ gs) w = plus w (copies gs w)

  project : ∀ gs x → read (orbit gs x) ≡ copies gs (read x)
  project [] x = neutral
  project (g ∷ gs) x rewrite linear (act g x) (orbit gs x)
                           | invariant g x | project gs x = refl

  same-response : ∀ g gs x y →
    (∀ a b → copies (g ∷ gs) a ≡ copies (g ∷ gs) b → a ≡ b) →
    orbit (g ∷ gs) x ≡ orbit (g ∷ gs) y → read x ≡ read y
  same-response g gs x y cancel eq =
    cancel (read x) (read y)
      (trans (sym (project (g ∷ gs) x))
             (trans (cong read eq) (project (g ∷ gs) y)))

-- Three dyadic radii give one second difference. Four give two.
-- In common integer units let a be the area signal, b the linear signal.
D₀ D₁ : Nat → Nat → Nat
D₀ a b = 9 * a + b
D₁ a b = 36 * a + 2 * b

twice : ∀ n → 2 * n ≡ n + n
twice n rewrite unit n = refl

area-isolated : ∀ a b → D₁ a b ≡ 18 * a + 2 * D₀ a b
area-isolated a b
  rewrite right 2 (9 * a) b | twice (9 * a)
        | sym (left 9 9 a) | sym (assoc (18 * a) (18 * a) (2 * b))
        | sym (left 18 18 a) = refl

linear-isolated : ∀ a b → 4 * D₀ a b ≡ D₁ a b + 2 * b
linear-isolated a b
  rewrite right 4 (9 * a) b | left 2 2 (9 * a)
        | twice (9 * a) | sym (left 9 9 a) | sym (left 18 18 a)
        | left 2 2 b | assoc (36 * a) (2 * b) (2 * b) = refl

-- Distinct positive coefficients are indistinguishable at the first stage.
three-alias : D₀ 1 10 ≡ D₀ 2 1
three-alias = refl
four-left : D₁ 1 10 ≡ 56
four-left = refl
four-right : D₁ 2 1 ≡ 74
four-right = refl
