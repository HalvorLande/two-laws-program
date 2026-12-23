{-# OPTIONS --safe --without-K #-}

-- Sprint 4, turn 1. Relativity for all matter, and one light cone where space is bent.
--
--   short-list-is-not-enough  two viewpoints can have the same odds at every single moment, and
--                             still differ in what comes next. So that item on the list of 2a is needed
--   one-weight                two things bounce off each other, and the sum of weight * momentum is
--                             kept as well as the sum of momentum. Then both have the same weight
--   all-one-weight            so all things that are linked by such meetings have the same weight
--   no-split                  light that turns right and light that turns left both bounce off some
--                             matter. So they have the same weight, and no far influence splits them
--   no-second-cone            two kinds of ripples, each with one strength for everything: one mixture
--                             of them acts on nothing at all
module Opus.S4_EverythingMoves where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Opus.S2_AreaLaw using (sym; trans; cong; cong₂)
open import Opus.S2_MustAnswer using (⊥; +assoc; +comm; spread; cancelˡ)

private
  swap : ∀ x y z → x + (y + z) ≡ y + (x + z)
  swap x y z = trans (sym (+assoc x y z)) (trans (cong (_+ z) (+comm x y)) (+assoc y x z))

  *zero : ∀ n → n * 0 ≡ 0
  *zero zero = refl
  *zero (suc n) = *zero n

  *suc : ∀ m n → m * suc n ≡ m + m * n
  *suc zero n = refl
  *suc (suc m) n = cong suc (trans (cong (n +_) (*suc m n)) (swap n m (m * n)))

  *comm : ∀ m n → m * n ≡ n * m
  *comm zero n = sym (*zero n)
  *comm (suc m) n = trans (cong (n +_) (*comm m n)) (sym (*suc n m))

  no : ∀ {n} → 0 ≡ suc n → ⊥
  no ()

  absurd : {A : Set} → ⊥ → A
  absurd ()

  pred-eq : ∀ {a b} → suc a ≡ suc b → a ≡ b
  pred-eq refl = refl

  -- a * (d + 1) = b * (d + 1) gives a = b
  divide : ∀ d a b → a * suc d ≡ b * suc d → a ≡ b
  divide d zero zero eq = refl
  divide d zero (suc b) eq = absurd (no eq)
  divide d (suc a) zero eq = absurd (no (sym eq))
  divide d (suc a) (suc b) eq = cong suc (divide d a b (cancelˡ d (a * suc d) (b * suc d) (pred-eq eq)))

-- Two worlds with two places and two moments. Odds are counted in halves. In both each place has odds
-- one half at each moment. In the first one stays, in the second one changes place.
now : Bool → Bool → Nat
now viewpoint place = 1

next : Bool → Bool → Bool → Nat
next true true true = 1
next true false false = 1
next true _ _ = 0
next false true false = 1
next false false true = 1
next false _ _ = 0

short-list-is-not-enough :
  Σ (∀ place → now true place ≡ now false place) λ _ →
  Σ (∀ place → next true true place + next true false place ≡ next false true place + next false false place) λ _ →
  next true true true ≡ next false true true → ⊥
short-list-is-not-enough = (λ _ → refl) , (λ { true → refl ; false → refl }) , λ ()

-- Along one direction: before, the first has q₁ + d + 1 and the second q₂. After, d + 1 has gone over.
one-weight : ∀ f₁ f₂ q₁ q₂ d →
  f₁ * (q₁ + suc d) + f₂ * q₂ ≡ f₁ * q₁ + f₂ * (q₂ + suc d) → f₁ ≡ f₂
one-weight f₁ f₂ q₁ q₂ d kept = divide d f₁ f₂ (cancelˡ (f₁ * q₁ + f₂ * q₂) _ _ (trans left (trans kept right)))
  where
  left : (f₁ * q₁ + f₂ * q₂) + f₁ * suc d ≡ f₁ * (q₁ + suc d) + f₂ * q₂
  left = trans (+assoc (f₁ * q₁) (f₂ * q₂) (f₁ * suc d))
    (trans (cong (f₁ * q₁ +_) (+comm (f₂ * q₂) (f₁ * suc d)))
      (trans (sym (+assoc (f₁ * q₁) (f₁ * suc d) (f₂ * q₂))) (cong (_+ f₂ * q₂) (sym (spread f₁ q₁ (suc d))))))
  right : f₁ * q₁ + f₂ * (q₂ + suc d) ≡ (f₁ * q₁ + f₂ * q₂) + f₂ * suc d
  right = trans (cong (f₁ * q₁ +_) (spread f₂ q₂ (suc d))) (sym (+assoc (f₁ * q₁) (f₂ * q₂) (f₂ * suc d)))

module _ {Kind : Set} (weight : Kind → Nat) where

  -- a meeting in which some momentum goes over, and both sums are kept
  record Bounce (a b : Kind) : Set where
    field
      q₁ q₂ d : Nat
      kept : weight a * (q₁ + suc d) + weight b * q₂ ≡ weight a * q₁ + weight b * (q₂ + suc d)

  data Linked : Kind → Kind → Set where
    here : ∀ {a} → Linked a a
    on   : ∀ {a b c} → Bounce a b → Linked b c → Linked a c
    back : ∀ {a b c} → Bounce b a → Linked b c → Linked a c

  meet : ∀ {a b} → Bounce a b → weight a ≡ weight b
  meet {a} {b} m = one-weight (weight a) (weight b) (Bounce.q₁ m) (Bounce.q₂ m) (Bounce.d m) (Bounce.kept m)

  all-one-weight : ∀ {a b} → Linked a b → weight a ≡ weight b
  all-one-weight here = refl
  all-one-weight (on m l) = trans (meet m) (all-one-weight l)
  all-one-weight (back m l) = trans (sym (meet m)) (all-one-weight l)

  no-split : ∀ {right left matter} → Bounce right matter → Bounce left matter → weight right ≡ weight left
  no-split r l = all-one-weight (on r (back l here))

-- c₂ of the first kind against c₁ of the second: the pulls cancel for every thing there is
no-second-cone : {Kind : Set} (f g : Kind → Nat) (c₁ c₂ : Nat) →
  (∀ k → f k ≡ c₁) → (∀ k → g k ≡ c₂) → ∀ k → c₂ * f k ≡ c₁ * g k
no-second-cone f g c₁ c₂ same₁ same₂ k =
  trans (cong (c₂ *_) (same₁ k)) (trans (*comm c₂ c₁) (cong (c₁ *_) (sym (same₂ k))))
