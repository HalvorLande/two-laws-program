{-# OPTIONS --safe --cubical --guardedness #-}

module Wall1.JetSeparation where

-- On ONE jet and ONE base, a twisted family admits coherent transport,
-- but a second family cannot even have a normalized forward action.
-- Groupoid truncation is a model of the eleven fields, not a claim
-- about any particular physical jet or about its public availability.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; invEquiv)
open import Cubical.Foundations.HLevels using (isSetRetract)
open import Cubical.Foundations.Univalence using (ua; uaβ)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Data.Unit.Base using (tt)
open import Cubical.Data.Bool.Base using (true)
open import Cubical.HITs.S1.Base using (S¹; base; loop; _·_; rotIsEquiv)
open import Cubical.HITs.S1.Properties using (isGroupoidS¹)
open import Cubical.HITs.Susp.Base using (Susp; north; south; merid)
import Cubical.HITs.GroupoidTruncation as G
open import Wall1.FixedJet using (Jet; cover; Action)
open import Wall1.Connection

trunc : Jet
trunc = record
  { F = G.∥_∥₃
  ; map = λ A B f → G.rec G.isGroupoidGroupoidTrunc (λ x → G.∣ f x ∣₃)
  ; η = λ A → G.∣_∣₃
  ; idempotent = λ A → snd (invEquiv (G.groupoidTruncIdempotent≃ G.isGroupoidGroupoidTrunc))
  ; bundle = λ A → Σ[ x ∈ A ] Σ[ y ∈ A ] (G.∣ y ∣₃ ≡ G.∣ x ∣₃)
  ; bundleEq = λ A → refl
  ; project = λ A → fst
  ; zeroJet = λ A x → x , x , refl
  ; retract = λ A x → refl
  ; compat = λ A g → G.∣ g tt ∣₃
  ; compatNat = λ A x → refl
  }

X : Type₀
X = S¹ × Susp S¹

f : X → G.∥ X ∥₃
f = Jet.η trunc X

x y : X
x = base , north
y = base , south

around : x ≡ x
around i = loop i , north

-- Pull back the tested double cover along the first projection. That
-- projection factors through truncation since the circle is a groupoid.
Q : G.∥ X ∥₃ → Type₀
Q z = cover (G.rec isGroupoidS¹ fst z)

problem : Problem
problem = request trunc X (λ z → cover (fst z)) x around true

local-payment : Problem.Payment problem
local-payment = Problem.complete problem (swap-motion trunc) (descend f Q)

local-composition : Connection.Composes (Problem.Payment.connection local-payment)
local-composition = descend-composes f Q

-- A circle's worth of meridians is detected by a small family over
-- the suspension. Transport along merid s rotates the circle by s.
private
  rot : S¹ → S¹ ≃ S¹
  rot s = (s ·_) , rotIsEquiv s

  detector : Susp S¹ → Type₀
  detector north = S¹
  detector south = S¹
  detector (merid s i) = ua (rot s) i

  read : Path (Susp S¹) north south → S¹
  read p = subst detector p base

  right-unit : (s : S¹) → s · base ≡ s
  right-unit base = refl
  right-unit (loop i) = refl

  detects : (s : S¹) → read (merid s) ≡ s
  detects s = uaβ (rot s) base ∙ right-unit s

  route : S¹ → x ≡ y
  route s i = base , merid s i

paths : X → Type₀
paths z = north ≡ snd z

-- A normalized action would recover every meridian from the set of
-- paths in the truncated base. Its retract S¹ would then be a set.
no-action : Action f paths → ⊥
no-action a = swap-motion trunc
  (cong (λ p → subst cover p true) (circle-set base base loop refl) ∙ transportRefl true)
  where
    back : f x ≡ f y → S¹
    back α = read (Action.act a x y α refl)

    follows : {z : X} (p : x ≡ z) → subst paths p refl ≡ cong snd p
    follows = J (λ z p → subst paths p refl ≡ cong snd p)
                (substRefl {B = paths} {x = x} refl)

    retr : (s : S¹) → back (cong f (route s)) ≡ s
    retr s = cong read (Action.on-path a (route s) refl ∙ follows (route s)) ∙ detects s

    circle-set : isSet S¹
    circle-set = isSetRetract (λ s → cong f (route s)) back retr
                   (G.isGroupoidGroupoidTrunc (f x) (f y))

no-global : Global trunc → ⊥
no-global g = no-action (Connection.action (g X paths))
