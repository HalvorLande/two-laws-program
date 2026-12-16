{-# OPTIONS --safe --without-K #-}

-- Equivalent tests for an entire assignment with dependent slots.
-- Each slot may have a different witness sample. The assembled
-- substitution is unique pointwise on declared slots.
module Wall1.ReflectCriterion where

open import Wall1.ReflectSyntax hiding (back)
open import Wall1.ReflectAssignment
open import Wall1.ReflectBackend using (Lookup; _×_)
open import Wall1.ReflectFresh
open import Wall1.ReflectLayout using (Layout; extend-layout)
open import Wall1.ReflectOne using (Samples; Sample; module Assemble)
open import Wall1.ReflectReadback using (clean)
import Wall1.ReflectFixed as P
import Wall1.ReflectShape as Shape
import Wall1.ReflectEta as E
import Wall1.ReflectSaturation as Satn
import Wall1.ReflectReduction as D
import Wall1.ReflectSubject as H
import Wall1.SpecializeDiamond as S
import LawV2.GenericSubstitutionNaturality as G

private variable V W : Set

arities : ∀ n → (V → Nat) → G.LiftN n V → Nat
arities zero α = α
arities (suc n) α = arities n (P.extend α)

covered : ∀ {F : Frame V} {α} → Shape.Total F α → ∀ n →
  Shape.Total (walk n F) (arities n α)
covered t zero = t
covered t (suc n) = covered (Shape.up t) n

saturate : ∀ {Γ Δ} {F : Frame V} {L α As B f e} →
  Layout Γ Δ F L → Satn.Profile Γ F α → Faces As → Face B →
  D.Strict L f (row (view F) As B) → Body F (size As) f e →
  P.Public (arities (size As) α) 0 (code (walk (size As) F) e)
saturate {F = F} w p []ᶠ b d (body a eq) =
  Satn.saturated w p a b (D.embed (H.expose d eq (clean F a)))
saturate {F = F} {B = B} w p (_∷ᶠ_ {A} {As} a as) b d (body term eq) =
  saturate (extend-layout w a S.same) (Satn.up p) as b
    (D.change (H.fresh d) (S.by-eq (row-ext (λ _ → refl)
      (λ { zero → refl ; (suc _) → refl }) As B))) (body term eq)

profile : ∀ Γ → Name → Nat
profile Γ = Shape.arity (Satn.width Γ)

module Result {Γ Ξ L h} (w : Layout Γ nil initial L) (b : Backend Ξ L h) where
  -- From one sample to the actual formal substitution, with a fresh
  -- presentation and agreement on every saturated expression.
  recover : Samples Ξ h →
    Σ Images (λ σ → MapTo basic Γ Ξ σ × Present Ξ h σ ×
      (∀ {e} → Sat Ξ e →
        emit (source (hidden ∘ h) (view initial)) e S.≈ code initial (act σ e)))
  recover s = M.images , M.public-map w , M.presented , M.saturated
    where module M = Assemble b s

  module Given {σ} (p : Present Ξ h σ) where
    seen = exposure {Ξ} {h} {σ} p

    -- Reconstructed types force saturation using the *actual* slot
    -- arities, even when the received samples used different profiles.
    complete : ∀ {i As B} → Slot Ξ i (decl As B) →
      P.Public (arities (size As) (profile Γ)) 0 (code (walk (size As) initial) (σ i))
    complete {i} {As} {B} v with formed b v
    ... | a , u = transfer (same-size σ As)
      (saturate w (Satn.standard-profile Γ) (surfaces seen a) (surface seen u)
       (D.change (checked b v) (domains seen a u))
       (convert-size (same-size σ As) (p v)))
      where
      transfer : ∀ {n m} → n ≡ m →
        P.Public (arities m (profile Γ)) 0 (code (walk m initial) (σ i)) →
        P.Public (arities n (profile Γ)) 0 (code (walk n initial) (σ i))
      transfer refl t = t

    -- Any other inert specialization now has a public image.
    every : ∀ {i As B} → Slot Ξ i (decl As B) →
      ∀ {δ} {τ : Sub (G.LiftN (size As) Name) W} →
      P.Fixed (arities (size As) (profile Γ)) δ τ →
      Σ _ (λ u → P.Public δ 0 u × (subst τ (E.probe (size As) (hidden (h i))) S.≈ u))
    every v {τ = τ} f = _ , P.forward f (complete v) , S.move τ (exposes (p v))

    samples : Samples Ξ h
    samples {i} {As} v = record
      { Target = G.LiftN (size As) Name
      ; before = arities (size As) (profile Γ)
      ; after = arities (size As) (profile Γ)
      ; names = covered (Satn.standard-total Γ) (size As)
      ; sub = G.id-sub
      ; inert = P.name
      ; observed = code (walk (size As) initial) (σ i)
      ; public-shape = complete v
      ; compared = S.via (S.by-eq (G.subst-id _)) (exposes (p v))
      }
