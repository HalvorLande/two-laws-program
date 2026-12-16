{-# OPTIONS --safe --without-K #-}

-- The counterexample is a valuation of the actual open question.
-- It is not a new closed constructor of U.
module Wall1.ReturnBoundary where

open import Wall1.ReturnSyntax
open import Wall1.ReturnModel
open import Wall1.ReturnSound
open import Wall1.ReturnSubstitution

P : Expr → Expr
P t = meta 0 (t ∷ [])

x m H D : Expr
x = meta 1 []
m = meta 2 []
H = elim unit-type point x
D = elim unit-type x x

family : Decl
family = decl (unit-type ∷ []) (sort 0)

on : Expr → Context
on t = empty ▻ family ▻ decl [] unit-type ▻ decl [] (P t)

Γ = on x

-- Interpret the predicate by the identity of the value chain,
-- x by its upper endpoint, and m by its lower endpoint.
first : List Bool → Bool
first [] = false
first (a ∷ _) = a

project : ∀ {as bs} → as ≤s bs → first as ≤ first bs
project none = low
project (cons h _) = h

bad : World
bad 0 = op first project
bad 1 = op (λ _ → true) (λ _ → high)
bad (suc (suc _)) = op (λ _ → false) (λ _ → low)

module Test (p : Policy) where
  open Check p
  open Eval p
  open Sound p

  real : ∀ t → El p (val bad base t) → Real (on t) bad
  real t h last stop = h
  real t h (old last) stop = full p
  real t h (old (old last)) (next _ stop) = full p
  real t h (old (old (old ())))

  -- Refutes delivery of *any* term, including after arbitrary cuts
  -- through other signatures. The input need not be retained verbatim.
  blocks : ∀ {a b e} → El p (val bad base a) → ¬ El p (val bad base b) →
           ¬ Der p (on a) nil e (P b)
  blocks {a} h k d = k (sound d bad base (real a h) tt)

  -- The same semantic obstruction excludes even a typed assignment
  -- from a realizable target to a source with no possible valuation.
  no-map : ∀ {Ξ σ} → (∀ μ → ¬ Real Ξ μ) → ¬ MapTo p Γ Ξ σ
  no-map {σ = σ} k s = k (pull bad σ) (reindex s bad (real x (full p)))

  distinct : ¬ (x ≈ point)
  distinct eq with Laws.equal p bad base eq
  ... | ()

no-return : ∀ {e} → ¬ Der basic Γ nil e (P point)
no-return = Test.blocks basic {x} {point} tt (λ ())

from-alone : ∀ {e} → ¬ Der fromSeed Γ nil e (P point)
from-alone = Test.blocks fromSeed {x} {point} tt (λ ())

to-alone : ∀ {e} → ¬ Der toSeed Γ nil e (P point)
to-alone = Test.blocks toSeed {x} {point} tt (λ ())

-- The stronger independence statements fail already on the missing
-- half of the two fixed tests. H is the common reconstructed section.
missing-in : ∀ {e} → ¬ Der fromSeed Γ nil e (P H)
missing-in = Test.blocks fromSeed {x} {H} tt (λ ())

missing-out : ∀ {e} → ¬ Der toSeed (on H) nil e (P point)
missing-out = Test.blocks toSeed {H} {point} tt (λ ())

index : ∀ {p t Δ} → Der p (on t) Δ x unit-type
index = call (old last) done

evidence : ∀ {p} → Der p Γ nil m (P x)
evidence = call last done

motive : ∀ {p t} → Der p (on t) (nil ▹ unit-type) (P (local 0)) (sort 0)
motive = call (old (old last)) (more (var here) done)

forward : ∀ {p} → Der p (on point) nil (elim (P (local 0)) m x) (P x)
forward = use motive (call last done) index

enter : ∀ {p} → To p → Der p Γ nil m (P H)
enter a = to (P (local 0)) a (var here) index evidence

leave : ∀ {p t q} → From p → Der p (on t) nil q (P H) → Der p (on t) nil q (P point)
leave a = from (P (local 0)) a intro index

pair-works : Der paired Γ nil m (P point)
pair-works = leave both-out (enter both-in)

direct-works : Der direct Γ nil m (P point)
direct-works = give (P (local 0)) allow motive index evidence

-- Even the paired rules, and even direct return as a contextual
-- retyping, do not force the open Unit equation.
still-open : ¬ (x ≈ point)
still-open = Test.distinct paired
