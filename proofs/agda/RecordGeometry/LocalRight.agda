{-# OPTIONS --safe --cubical --guardedness #-}

module RecordGeometry.LocalRight where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (Bool; false; true; not; false≢true)
open import Cubical.Data.Empty.Base using (⊥)
import Cubical.Data.Empty as ⊥
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Maybe.Base using (Maybe; just; nothing)

private
  equal : Bool → Bool → Bool
  equal false b = not b
  equal true b = b

  exact : ∀ a b → equal a b ≡ true → a ≡ b
  exact false false _ = refl
  exact false true p = ⊥.rec (false≢true p)
  exact true b p = sym p

  accepts : ∀ a b → a ≡ b → equal a b ≡ true
  accepts false false _ = refl
  accepts false true p = ⊥.rec (false≢true p)
  accepts true b p = sym p

  recover : ∀ q b → (q ≡ true → false ≡ b) → (false ≡ b → q ≡ true) → not q ≡ b
  recover true b sound _ = sound refl
  recover false true _ _ = refl
  recover false false _ complete = ⊥.rec (false≢true (complete refl))

-- All inputs available after the issuer disappears must be in view.
-- A claim is just a bit. No issuer proof or opening accompanies it.
module Local (History View : Type₀) (view : History → View) (value : History → Bool) where
  Read : Type₀
  Read = Σ[ read ∈ (View → Bool) ] ((h : History) → read (view h) ≡ value h)

  record Challenge : Type₀ where
    constructor challenge
    field
      check : View → Bool → Bool
      sound : ∀ h b → check (view h) b ≡ true → b ≡ value h
      complete : ∀ h b → b ≡ value h → check (view h) b ≡ true

  -- Even one fixed claim suffices. Construct a factor through view directly.
  false-test : (test : View → Bool) →
               (∀ h → test (view h) ≡ true → false ≡ value h) →
               (∀ h → false ≡ value h → test (view h) ≡ true) → Read
  false-test test s c =
    (λ v → not (test v)) , λ h → recover (test (view h)) (value h) (s h) (c h)

  challenge→read : Challenge → Read
  challenge→read (challenge check s c) =
    false-test (λ v → check v false) (λ h → s h false) (λ h → c h false)

  read→challenge : Read → Challenge
  read→challenge (read , ok) = challenge (λ v b → equal b (read v))
    (λ h b p → exact b (read (view h)) p ∙ ok h)
    (λ h b p → accepts b (read (view h)) (p ∙ sym (ok h)))

  same-view : Read → ∀ x y → view x ≡ view y → value x ≡ value y
  same-view (read , ok) x y p = sym (ok x) ∙ cong read p ∙ ok y

module Reciprocal where
  -- The two bits vary independently. A handle names an issuer, never its bit.
  History = Bool × Bool
  data Issuer : Type₀ where A B : Issuer
  View = Bool × Issuer

  atA atB : History → View
  atA h = fst h , B
  atB h = snd h , A

  authorized : Issuer → View → Bool
  authorized A (_ , A) = true
  authorized A (_ , B) = false
  authorized B (_ , A) = false
  authorized B (_ , B) = true

  receipts : ∀ h → (authorized B (atA h) ≡ true) × (authorized A (atB h) ≡ true)
  receipts h = refl , refl

  -- The online service also has the named issuer's live view.
  serve : Issuer → View → View → Maybe Bool
  serve i client issuer with authorized i client
  ... | true = just (fst issuer)
  ... | false = nothing

  online : ∀ h → (serve B (atA h) (atB h) ≡ just (snd h)) ×
                 (serve A (atB h) (atA h) ≡ just (fst h))
  online h = refl , refl

  module Left = Local History View atA snd
  module Right = Local History View atB fst

  no-left : Left.Read → ⊥
  no-left r = false≢true (Left.same-view r (false , false) (false , true) refl)

  no-right : Right.Read → ⊥
  no-right r = false≢true (Right.same-view r (false , false) (true , false) refl)

  no-left-challenge : Left.Challenge → ⊥
  no-left-challenge c = no-left (Left.challenge→read c)

  no-right-challenge : Right.Challenge → ⊥
  no-right-challenge c = no-right (Right.challenge→read c)
