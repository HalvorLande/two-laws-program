{-# OPTIONS --safe --without-K #-}

-- The family F : [U,U] Sort 0 in CoverMotive. The same two checked
-- terms collide in every typed test that replaces F. This remains
-- true for arbitrary panels, even when the replacement is injective
-- on complete public expressions.
module Wall1.CoverFamilyPanel where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import LawV2.GenericSubstitutionNaturality
open import LawV2.SelfContainmentGenerativity using (_⊎_; inl; inr)
open import Wall1.ReflectSyntax using (Name; slot; code; initial)
open import Wall1.ReflectBackend using (split)
open import Wall1.ReflectAssignment using (app-cong)
open import Wall1.CoverMotive using (α; f; x; L; binary; original; answer; checked; outside; strict-F)
open import Wall1.CoverForward using (Choice; keep; replace; Presented; Allowed; forward)
open import Wall1.CoverErase using (Index; here; there)
import Wall1.CoverMotive as M
import Wall1.ReflectFixed as P
import Wall1.ReflectReduction as D
import Wall1.ReflectEta as E
import Wall1.CompositionSyntax as C
import Wall1.ConsumerSyntax as K
import Wall1.SpecializeDiamond as S
open S using (_≈_; same)

private variable ρ : Sub Name Name

Retained : Sub Name Name → Set
Retained ρ = ρ (slot 0) ≡ f

Changed : Sub Name Name → Set
Changed ρ = Retained ρ → K.Empty

private
  -- Splitting the checked product fixes the second lambda's domain
  -- up to conversion. One application then exposes a genuine lambda,
  -- so its eta expansion already agrees by stock conversion.
  partial : ∀ {g} → Choice α (slot 0) g → D.Strict L g binary →
    (g ≡ f → K.Empty) → ∀ i →
    k-app g i ≈ k-lam k-unit-ty (E.probe 1 (k-app g i))
  partial keep d h i with h refl
  ... | ()
  partial (replace {A} {B} {b} _ p) (D.lam _ (D.lam _ _ d) e) h i with split e
  ... | _ , cod with split (S.via d cod)
  ...   | dom , _ = E.exact (tcons k-unit-ty tnil) same
    (_ , S.step (S.beta (S.stay _) (S.stay i)) S.stop ,
       E.next (S.move (C.one i) dom) E.finish)

  answer-visible : P.Public α 0 (code initial answer)
  answer-visible = P.feed (P.feed (P.motive
    (P.feed (P.feed (P.name _) (P.name _)) (P.name _))) (P.name _)) (P.name _)

collision : Allowed α ρ → D.Typed L L ρ → Changed ρ →
  subst ρ original ≈ subst ρ (code initial answer)
collision {ρ} a h miss = app-cong (app-cong (app-cong same e) same) same
  where
  e = partial (a (slot 0)) (D.reindex {L = L} {M = L} {σ = ρ} h strict-F) miss (subst ρ x)

delivered : Allowed α ρ → D.Typed L L ρ → Changed ρ → Presented α (subst ρ original)
delivered {ρ} a h miss with forward a answer-visible
... | u , p , e = u , p , S.via (collision {ρ} a h miss) e

module Panel {I : Set} (test : I → Sub Name Name)
  (allowed : ∀ i → Allowed α (test i)) (typed : ∀ i → D.Typed L L (test i)) where

  Reflects = ∀ {v T} → D.Strict L v T →
    (∀ i → Presented α (subst (test i) v)) → Presented α v

  sufficient : Σ I (λ i → Retained (test i)) → Reflects
  sufficient (i , e) d p = M.sufficient {test i} (allowed i) e d (p i)

  fails : (∀ i → Changed (test i)) → Reflects → K.Empty
  fails miss r with r checked (λ i → delivered {test i} (allowed i) (typed i) (miss i))
  ... | v , p , e = outside p e

private
  decide : ∀ {g} → Choice α (slot 0) g → (g ≡ f) ⊎ (g ≡ f → K.Empty)
  decide keep = inl refl
  decide (replace _ _) = inr (λ ())

  search : ∀ {n} (test : Index n → Sub Name Name) → (∀ i → Allowed α (test i)) →
    Σ _ (λ i → Retained (test i)) ⊎ (∀ i → Changed (test i))
  search {zero} test valid = inr (λ ())
  search {suc n} test valid with decide (valid here (slot 0))
  ... | inl e = inl (here , e)
  ... | inr miss with search (test ∘ there) (λ i → valid (there i))
  ...   | inl (i , e) = inl (there i , e)
  ...   | inr tail = inr (λ { here → miss ; (there i) → tail i })

-- Finiteness supplies the witness, without excluded middle or choice.
module Finite {n : Nat} (test : Index n → Sub Name Name)
  (allowed : ∀ i → Allowed α (test i)) (typed : ∀ i → D.Typed L L (test i)) where
  open Panel test allowed typed public

  necessary : Reflects → Σ _ (λ i → Retained (test i))
  necessary r with search test allowed
  ... | inl e = e
  ... | inr miss with fails miss r
  ...   | ()
