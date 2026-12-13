{-# OPTIONS --safe --cubical --guardedness #-}

module Wall1.RoutesHigher where

-- A proof-relevant control, external to the public calculus.
-- Hold both routes, and even all of their actions, fixed. What if
-- the comparison BETWEEN the routes is itself an observable port?
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
  using (_≃_; isEquiv; compEquiv; invEquiv; invEq; secEq; retEq; isPropIsEquiv; idEquiv)
open import Cubical.Foundations.Equiv.Properties using (congEquiv)
open import Cubical.Foundations.Univalence using (univalence; pathToEquiv; pathToEquivRefl)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Sigma using (Σ≡PropEquiv)
open import Cubical.Data.Bool using (Bool; false; true; false≢true)
open import Cubical.HITs.Delooping.Two.Base using (Bℤ₂)
import Cubical.Data.Empty
import Wall1.ActionWitness as W

-- Applicable to ANY comparison of composites over a varying inner
-- change. The family can include the data of the outer rule.
module Generic {ℓ ℓ′} {A : Type ℓ} (a : A) (D : (b : A) → a ≡ b → Type ℓ′) where
  Choices = (b : A) (q : a ≡ b) → D b q
  at-id : Choices → D a refl
  at-id h = h a refl

  extend : D a refl → Choices
  extend h _ = J D h

  recover : (h : Choices) → extend (at-id h) ≡ h
  recover h = funExt λ y → funExt λ q →
    J (λ z e → extend (at-id h) z e ≡ h z e) (JRefl D (at-id h)) q

  restrict : Choices ≃ D a refl
  restrict = isoToEquiv (iso at-id extend (JRefl D) recover)

  -- The entire space of choices with a prescribed reflexive value
  -- (including the normalization proof) is contractible.
  normalized : (z : D a refl) → isContr (Σ[ h ∈ Choices ] (at-id h ≡ z))
  normalized = isEquiv.equiv-proof (snd restrict)

-- For w = id with the reflexive comparison, both paths have the
-- same normal form q after removing unit paths. A filler between
-- these common representatives is a loop at q.
module Idle {ℓ} {A : Type ℓ} (a : A) where
  module G = Generic a (λ _ q → q ≡ q)
  open G public
  flat : Choices
  flat b q = refl

  unique : isContr (Σ[ h ∈ Choices ] (at-id h ≡ refl))
  unique = normalized refl

-- This example deliberately moves to the next universe. Endpoints
-- are small types. No small internal code for the universe is used.
module Example where
  module I = Idle {A = Type₀} Bℤ₂

  -- At the base point of the family of tests, a loop of the identity
  -- path of Bℤ₂ is the same information as a homotopy id ~ id.
  private
    idB = idEquiv Bℤ₂
    idp : Bℤ₂ ≡ Bℤ₂
    idp = refl
    paths : (idp ≡ idp) ≃ (idB ≡ idB)
    paths = compEquiv (congEquiv {x = idp} {y = idp} univalence)
      (pathToEquiv (λ i → pathToEquivRefl {A = Bℤ₂} i ≡ pathToEquivRefl {A = Bℤ₂} i))

    functions : (idB ≡ idB) ≃ (fst idB ≡ fst idB)
    functions = invEquiv (Σ≡PropEquiv isPropIsEquiv {u = idB} {v = idB})

    pointwise : (fst idB ≡ fst idB) ≃ W.Beta
    pointwise = isoToEquiv (iso funExt⁻ funExt (λ _ → refl) (λ _ → refl))

  decode : I.Choices ≃ W.Beta
  decode = compEquiv I.restrict (compEquiv paths (compEquiv functions pointwise))

  exact : I.Choices ≃ Bool
  exact = compEquiv decode W.complete
  -- This test reads the returned value via the two-sheeted cover.
  -- Parameterizing by the decoding equivalence also keeps cubical
  -- evaluation independent of its particular inverse implementation.
  module Reading (e : I.Choices ≃ W.Beta) where
    read : I.Choices → Bool
    read h = W.observe (fst e h)

    choose : Bool → I.Choices
    choose b = invEq e (W.choose b)

    test : ∀ b → read (choose b) ≡ b
    test b = cong W.observe (secEq e (W.choose b)) ∙ W.action b

    separate : choose false ≡ choose true → Cubical.Data.Empty.⊥
    separate p = false≢true (sym (test false) ∙ cong read p ∙ test true)

    equivariant : (h : I.Choices) (f : Bℤ₂ ≃ Bℤ₂) (x : Bℤ₂) →
      cong (fst f) (fst e h x) ≡ fst e h (fst f x)
    equivariant h = W.equivariant (fst e h)

  module Observer = Reading decode


