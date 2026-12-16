{-# OPTIONS --safe --without-K #-}

module Wall1.CoverSelector where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import LawV2.GenericSubstitutionNaturality
open import Wall1.ReflectFixed using (Public; extend)
open import Wall1.ReflectBackend using (_×_)
import Wall1.ReflectFixed as P
import Wall1.CompositionSyntax as C
import Wall1.ConsumerSyntax as K
import Wall1.SpecializeDiamond as S

open import Wall1.CoverBody using (Both)
open import Wall1.CoverImage using (Run; keep; change)
open import Wall1.CoverGuard using (Safe; reflect; preserve; point-data)
open import Wall1.CoverForward using (Presented)
open import Wall1.ReflectSelector using (Slot; P; v; w; S; z; b; ar)
import Wall1.CoverErase as E
import Wall1.ReflectReduction as D
import Wall1.CoverPrefixPanel as Prefix
open import Wall1.CoverPrefixPanel using (module Readout)

-- The chosen S cannot be the family of E after just one input.
private
  mark : Slot → Set
  mark x = x ≡ S

  safe : Safe E.L mark id
  safe .S refl = point-data {L = E.L} {x = S} {A = E.base} {B = C.up E.base} {p = P}
    (λ { refl → S.same })

  run : ∀ {T} → Both ar T → Run ar mark (E.install T)
  run h P = keep
  run h v = keep
  run h w = keep
  run h S = change refl refl h
  run h z = keep
  run h b = keep

one : ∀ {T t A} → Both ar T → D.Strict E.L t A →
      Presented ar (subst (E.install T) t) → Presented ar t
one {T} {t} h d = reflect {σ = E.install T} {t = t} safe (run h) d

-- Constructive equivalence for the fixed selector context, including
-- the empty panel. Both inputs must survive together in one test.
module Finite {n : Nat} (test : E.Index n → E.Template) (valid : ∀ i → E.Body (test i)) where
  open E.Finite test valid public

  sufficient : Σ _ (λ i → Both ar (test i)) → Reflects
  sufficient (i , h) d seen = one h d (seen i)

  forward : ∀ {t} → Presented ar t → ∀ i → Presented ar (subst (E.install (test i)) t)
  forward {t} p i = preserve {σ = E.install (test i)} (E.allowed (valid i)) p

-- A concrete one-test solution when an independent readout d is
-- available. The typed assignment is Readout.assignment.
module WithReadout where
  open Readout
  marked : Z → Set
  marked x = x ≡ free S

  good : Safe Γ marked id
  good .(free S) refl = point-data {L = Γ} {x = free S} {A = base} {B = C.up base} {p = free P}
    (λ { refl → S.same })

  test : Run arity marked test-map
  test bound = keep
  test (free P) = keep
  test (free v) = keep
  test (free w) = keep
  test (free S) = change refl refl covers-both
  test (free z) = keep
  test (free b) = keep

  sufficient : ∀ {t A} → D.Strict Γ t A → Presented arity (subst test-map t) → Presented arity t
  sufficient {t} = reflect {σ = test-map} {t = t} good test
