{-# OPTIONS --safe --without-K #-}

-- Replay the public shape of the native experiment. A supplied
-- two-parameter slot may be used. Discharging it is a different map.
module Wall1.ReturnPremise where

open import Wall1.ReturnSyntax
open import Wall1.ReturnModel
open import Wall1.ReturnSound
open import Wall1.ReturnBoundary
open import Wall1.TransportAnchor using (Goal; typed; transport; equation)

K : Decl
K = decl (unit-type ∷ P (local 0) ∷ []) (P point)

Ξ : Context
Ξ = empty ▻ family ▻ K ▻ decl [] unit-type ▻ decl [] (P (meta 2 []))

invoke : Expr
invoke = meta 1 (meta 2 [] ∷ meta 3 [] ∷ [])

available : ∀ {p} → Der p Ξ nil invoke (P point)
available = call (old (old last)) (more (call (old last) done) (more (call last done) done))

-- Even changing x and m is of no help if the image of the family
-- retains its separating values. Test K at the *other* argument with
-- the point as payload. This also rules out a prefix-only solution.
module Obstruction (p : Policy) (empty-at-point : ¬ El p false) where
  open Check p
  open Eval p
  open Sound p

  separates : ∀ {σ} → El p (run (pull bad σ 0) (true ∷ [])) →
    ¬ El p (run (pull bad σ 0) (false ∷ [])) → ¬ MapTo p Γ Ξ σ
  separates {σ} live dead s = dead (reindex s bad (Test.real p x (full p))
    (old (old last)) {true ∷ false ∷ []} (next (full p) (next live stop)))

  fixed : ∀ {σ} → σ 0 ≡ P (local 0) → ¬ MapTo p Γ Ξ σ
  fixed {σ} h = separates {σ} at-x at-star
    where
    at-x : El p (run (pull bad σ 0) (true ∷ []))
    at-x rewrite h = full p
    at-star : ¬ El p (run (pull bad σ 0) (false ∷ []))
    at-star rewrite h = empty-at-point

no-fill : ∀ {σ} → σ 0 ≡ P (local 0) → ¬ MapTo basic Γ Ξ σ
no-fill = Obstruction.fixed basic (λ ())

-- The evidence-preserving rule, if added, can fill K even with the
-- bare payload as its underlying expression. Checking that expression
-- without the rule does not establish the same target.
fill : Images
fill 0 = P (local 0)
fill 1 = local 0
fill 2 = x
fill (suc (suc (suc _))) = m

with-return : MapTo direct Γ Ξ fill
with-return = bodies λ where
  last → evidence
  (old last) → index
  (old (old last)) → give (P (local 0)) allow (call (old (old last)) (more (var here) done))
    (var (there here)) (var here)
  (old (old (old last))) → motive
  (old (old (old (old ()))))

discharged : Der direct Γ nil m (P point)
discharged = cut available with-return refl

-- The literal registered Unit call in the expanded presentation.
-- The generic schema operation adds Q and q, leaving q unchanged.
seedCtx = empty ▻ family ▻ decl [] (P point)
callCtx = seedCtx ▻ decl [] unit-type
seed = meta 1 []
section : Expr → Expr
section t = elim (P (local 0)) seed t

use-schema : Der basic callCtx nil (section (meta 2 [])) (P (meta 2 []))
use-schema = use (call (old (old last)) (more (var here) done))
                 (call (old last) done) (call last done)

Checks : Goal → Set
Checks (typed ctx e A) = Der basic ctx nil e A

receipt : Checks (transport (equation seedCtx (section point) seed (P point)))
receipt = conv (call last done) (through (meta 2 (local 0 ∷ [])) compute)
