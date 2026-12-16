{-# OPTIONS --safe --without-K #-}

-- A prescribed raw probe. Keep the target context intact and replace
-- all the fresh formal arguments by the point. This can be ill-typed
-- as a client query. It is used only inside a test of syntactic shape.
module Wall1.ReflectCollapse where

open import Wall1.ReflectSyntax
open import Wall1.ReflectBackend using (_×_)
open import Wall1.ReflectAssignment
open import Wall1.ReflectFresh
open import Wall1.ReflectOne
open import Wall1.ReflectCriterion
open import Wall1.ReflectLayout using (Layout)
open import Wall1.ReflectFusion using (both; fuse)
open import Wall1.ReflectReadback using (clean)
open import Wall1.ForkLift using (to-normal)
import Wall1.ReflectFixed as P
import Wall1.ReflectSaturation as A
import Wall1.ReflectEta as E
import Wall1.SpecializeDiamond as S
import LawV2.GenericSubstitutionNaturality as G
open G using (LiftN)

private variable V W : Set

drop : Sub (Lift V) V
drop bound = k-unit
drop (free x) = k-var x

collapse : ∀ n → Sub (LiftN n V) V
collapse zero = G.id-sub
collapse (suc n) = subst drop ∘ collapse n

fixed : ∀ n (α : V → Nat) → P.Fixed (arities n α) α (collapse n)
fixed zero α = P.name
fixed (suc n) α x = P.forward {α = P.extend α} {δ = α} {σ = drop} (λ { bound → P.star ; (free i) → P.name i })
  (fixed n (P.extend α) x)

test-term : ∀ n → KTm V → KTm V
test-term n f = subst (collapse n) (E.probe n f)

-- This statement specifies a finite family of tests. No search over
-- contexts, assignments to earlier slots, or well-typed tuples.
Panel : Context → Context → (Nat → KTm Nat) → Set
Panel Γ Ξ h = ∀ {i As B} → Slot Ξ i (decl As B) →
  Σ _ (λ u → P.Public (profile Γ) 0 u × (test-term (size As) (hidden (h i)) S.≈ u))

samples : ∀ {Γ Ξ h} → Panel Γ Ξ h → Samples Ξ h
samples {Γ} {Ξ} {h} p {i} {As} v with p v
... | u , shape , eq = record
  { Target = Name
  ; before = arities (size As) (profile Γ)
  ; after = profile Γ
  ; names = covered (A.standard-total Γ) (size As)
  ; sub = collapse (size As)
  ; inert = fixed (size As) (profile Γ)
  ; observed = u
  ; public-shape = shape
  ; compared = eq
  }

-- Ordinary simultaneous backend substitution on the actual KTm
-- variables. Outer locals, if any, are carried unchanged.
install : (Nat → KTm Nat) → Sub Name Name
install h (slot i) = hidden (h i)
install h (pos i) = k-var (pos i)

module Test {Γ Ξ L h} (w : Layout Γ nil initial L) (b : Backend Ξ L h) where
  necessary : ∀ {σ} → Present Ξ h σ → Panel Γ Ξ h
  necessary {σ} p {As = As} v = Result.Given.every w b {σ} p v (fixed (size As) (profile Γ))

  module Passed (ok : Panel Γ Ξ h) where
    module M = Assemble b (samples {Γ} {Ξ} {h} ok)
    open M using (images; presented; canonical) public

    actual : MapTo basic Γ Ξ images
    actual = M.public-map w

    -- A directed reduction to the exact public normal form. No
    -- assertion about a raw receipt before normalization is made.
    normalize : ∀ {e} → Sat Ξ e →
      subst (install h) (code initial e) S.↠ code initial (act images e)
    normalize {e} t = to-normal (clean initial (surface seen t))
      (S.via (S.by-eq (fuse {σ = install h} {view initial}
        {source (hidden ∘ h) (view initial)} (both (λ _ → refl) (λ _ → refl)) e))
        (M.saturated t))
      where seen = exposure {Ξ} {h} {images} presented

    replay : ∀ {e T} → Der basic Ξ nil e T → Sat Ξ e → Sat Ξ T →
      Der basic Γ nil (act images e) (act images T) ×
      (subst (install h) (code initial e) S.↠ code initial (act images e)) ×
      (subst (install h) (code initial T) S.↠ code initial (act images T))
    replay d t a = cut d actual refl , normalize t , normalize a
