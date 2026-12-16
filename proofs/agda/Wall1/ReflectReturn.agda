{-# OPTIONS --safe --without-K #-}

-- The actual return slot. Every checked backend inhabitant over P
-- alone is excluded from the one-sample test, not just a chosen term.
module Wall1.ReflectReturn where

open import Wall1.ReflectSyntax
open import Wall1.ReflectFresh using (Body; walk; unroll)
open import Wall1.ReflectOne using (Sample; one)
open import Wall1.ReflectLayout using (table; standard)
open import Wall1.ReflectBackend using (add)
open import Wall1.ReturnBoundary using (P; family; x; m; index; evidence; no-return)
open import LawV2.SelfContainmentGenerativity using (⊥; ¬_)
import Wall1.ReflectReduction as D
import Wall1.ReflectEta as E
import Wall1.CompositionSyntax as C
import Wall1.SpecializeDiamond as S
import Wall1.ConsumerSyntax as K

prefix = empty ▻ family
L = table prefix nil initial
domains = unit-type ∷ P (local 0) ∷ []
result = P point
target = row (view initial) domains result

forbidden : ∀ {e} → ¬ Der basic prefix (params domains) e result
forbidden {e} d = no-return (locals {As = domains} {as = x ∷ m ∷ []} {e = e} {A = result}
  (include {Ξ = prefix} (λ u → old (old u)) d) (more index (more evidence done)))

no-body : ∀ {f e} → D.Strict L f target → ¬ (Body initial 2 f e)
no-body d p = forbidden (unroll (standard prefix nil initial)
  (owner ∷ᶠ named (variable′ ∷ᶠ []ᶠ) ∷ᶠ []ᶠ) (named (star ∷ᶠ []ᶠ)) d p)

-- A Sample lives one universe higher than the public code.
no-sample : ∀ {f} → D.Strict L f target →
  Sample (walk 2 initial) (E.probe 2 f) → ⊥
no-sample d s with one {γ = view initial} {domains} {result} initial d s
... | e , p = no-body d p

-- Non-vacuity in Strict. The method of the function-valued motive
-- z ↦ (P z → P *) is the identity at P(*).
p = k-var {Name} (slot 0)
a = k-app p k-unit
family-type = k-pi {Name} k-unit-ty (k-sort 0)
arrow = k-pi (k-app (C.up p) C.here) (C.up (C.up a))
motive = k-lam k-unit-ty arrow
ident = k-lam a C.here

predicate : D.Strict L p family-type
predicate = D.var {A = family-type}
  ((unit-type ∷ []) , sort 0 , last , (owner ∷ᶠ []ᶠ) , universe , S.same) S.same

formed : D.Strict L a (k-sort 0)
formed = D.app predicate (D.point S.same) S.same

function-family : D.Strict L motive family-type
function-family = D.lam (D.owner S.same)
  (D.pi (D.app (D.wk predicate) (D.var S.same S.same) S.same)
        (D.wk (D.wk formed)) S.same) S.same

method : D.Strict L ident (k-app motive k-unit)
method = D.lam formed (D.var S.same S.same)
  (S.back (S.forward (S.step (S.beta (S.stay arrow) S.star) S.stop)))

implementation = k-lam k-unit-ty (K.use (C.up motive) (C.up ident) C.here)

checks : D.Strict L implementation target
checks = D.lam (D.owner S.same)
  (D.app (D.wk (D.app (D.app (D.global S.same) function-family S.same) method S.same))
    (D.var S.same S.same)
    (S.forward (S.step (S.beta (S.stay (rename (lift-ren free) arrow)) S.var) S.stop))) S.same

excluded : Sample (walk 2 initial) (E.probe 2 implementation) → ⊥
excluded = no-sample checks
