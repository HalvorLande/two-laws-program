{-# OPTIONS --safe --without-K #-}

-- The phase is stored at each site. Even a defect in the phase pattern
-- cannot cause a collision. Equalities are pointwise, without funext.
module RecordGeometry.LocalBrick where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Nat using (Nat; zero; suc)

flip : Bool → Bool
flip false = true
flip true = false

twice : ∀ b → flip (flip b) ≡ b
twice false = refl
twice true = refl

module Line {V A : Set} (L R : V → V)
            (lr : ∀ x → L (R x) ≡ x) (rl : ∀ x → R (L x) ≡ x) where
  Phase = V → Bool
  Data = V → A

  -- false points right, true points left. Only mutual requests swap.
  pick : Bool → Bool → Bool → A → A → A → A
  pick _ false true  l m r = r
  pick _ false false l m r = m
  pick false true _  l m r = l
  pick true true _   l m r = m

  brick : Phase → Data → Data
  brick p d i = pick (p (L i)) (p i) (p (R i)) (d (L i)) (d i) (d (R i))

  local : ∀ a b c e f (u v w x y : A) →
    pick b c e (pick a b c u v w) (pick b c e v w x) (pick c e f w x y) ≡ w
  local a b false false f u v w x y = refl
  local a b false true  f u v w x y = refl
  local a false true e  f u v w x y = refl
  local a true true e   f u v w x y = refl

  unbrick : ∀ p d i → brick p (brick p d) i ≡ d i
  unbrick p d i rewrite lr i | rl i =
    local (p (L (L i))) (p (L i)) (p i) (p (R i)) (p (R (R i)))
          (d (L (L i))) (d (L i)) (d i) (d (R i)) (d (R (R i)))

  tick : Phase → Phase
  tick p i = flip (p i)

  step : Phase → Data → Data
  step = brick

  back : Phase → Data → Data
  back p d = brick (tick p) d

  recover : ∀ p d i → back (tick p) (step p d) i ≡ d i
  recover p d i rewrite twice (p (L i)) | twice (p i) | twice (p (R i)) =
    unbrick p d i

  reverse : ∀ p d i → step (tick p) (back p d) i ≡ d i
  reverse p d i = unbrick (tick p) d i

-- Two possible paths for one hidden seed, regardless of time.
-- No path counting by a new independent branch at each step.
module Seed {A : Set} (run : Bool → A → A) where
  evolve : Nat → Bool → A → A
  evolve zero p x = x
  evolve (suc n) p x = evolve n (flip p) (run p x)

  data Either (x y : A) : A → Set where
    first : Either x y x
    second : Either x y y

  support : ∀ n x p →
    Either (evolve n false x) (evolve n true x) (evolve n p x)
  support n x false = first
  support n x true = second
