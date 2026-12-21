{-# OPTIONS --safe --without-K #-}
-- Direction versus frame. Purely algebraic part of the compass audit.
module RecordGeometry.CompassOrbit where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)

data Empty : Set where

sym : ∀ {A : Set} {a b : A} → a ≡ b → b ≡ a
sym refl = refl

join : ∀ {A : Set} {a b c : A} → a ≡ b → b ≡ c → a ≡ c
join refl q = q

mapEq : ∀ {A B : Set} (f : A → B) {a b} → a ≡ b → f a ≡ f b
mapEq f refl = refl

-- Frames g and h have relative transformation (relative h g).
-- Applying it to the reference point equals undoing h at the g image.
module Orbit (Frame X Y : Set) (x₀ : X) (y₀ : Y)
             (place : Frame → X) (output : Frame → Y)
             (relative : Frame → Frame → Frame)
             (undoX : Frame → X → X) (undoY : Frame → Y → Y)
             (relX : ∀ h g → place (relative h g) ≡ undoX h (place g))
             (relY : ∀ h g → output (relative h g) ≡ undoY h (output g))
             (baseX : ∀ h → undoX h (place h) ≡ x₀)
             (baseY : ∀ h → undoY h (output h) ≡ y₀)
             (injective : ∀ h {u v} → undoY h u ≡ undoY h v → u ≡ v)
             (choose : X → Frame) (ontoX : ∀ x → place (choose x) ≡ x) where

  Fixed : Set
  Fixed = ∀ r → place r ≡ x₀ → output r ≡ y₀

  Represents : (X → Y) → Set
  Represents f = ∀ g → f (place g) ≡ output g

  necessary : ∀ f → Represents f → f x₀ ≡ y₀ → Fixed
  necessary f rep atBase r p =
    join (sym (rep r)) (join (mapEq f p) atBase)

  same-direction : Fixed → ∀ h g → place g ≡ place h → output g ≡ output h
  same-direction fixed h g equal =
    let atBase = join (relX h g) (join (mapEq (undoX h) equal) (baseX h))
        same = fixed (relative h g) atBase
    in injective h (join (sym (relY h g)) (join same (sym (baseY h))))

  compass : X → Y
  compass x = output (choose x)

  sufficient : Fixed → Represents compass
  sufficient fixed g = same-direction fixed g (choose (place g)) (ontoX (place g))

  all-directions-reach : Fixed → (∀ y → Σ Frame (λ g → output g ≡ y)) →
                         ∀ y → Σ X (λ x → compass x ≡ y)
  all-directions-reach fixed onto y =
    let witness = onto y
        g = fst witness
    in place g , join (sufficient fixed g) (snd witness)

-- Quarter-turn on signed coordinate triples. Any number of such turns
-- preserves z, so an equatorial vector cannot reach the north pole.
data Sign : Set where
  minus nil plus : Sign

neg : Sign → Sign
neg minus = plus
neg nil = nil
neg plus = minus

record Vec : Set where
  constructor vec
  field x y z : Sign

open Vec

turn : Vec → Vec
turn (vec a b c) = vec (neg b) a c

orbit : Nat → Vec → Vec
orbit zero v = v
orbit (suc k) v = turn (orbit k v)

planar-orbit-preserves-z : ∀ k v → z (orbit k v) ≡ z v
planar-orbit-preserves-z zero v = refl
planar-orbit-preserves-z (suc k) v = planar-orbit-preserves-z k v

planar-cannot-reach-pole : ∀ k → orbit k (vec plus nil nil) ≡ vec nil nil plus → Empty
planar-cannot-reach-pole k eq =
  impossible (join (sym (planar-orbit-preserves-z k (vec plus nil nil))) (mapEq z eq))
  where
    impossible : nil ≡ plus → Empty
    impossible ()

