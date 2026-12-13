{-# OPTIONS --safe --without-K #-}

module Wall1.SeedReadback where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (_,_)
open import LawV2.SelfContainmentGenerativity
  using (_×_; _,_; ¬_; sym; trans; cong; Iso)
open _×_ using (proj₁; proj₂)
open Iso
open import Wall1.FirstStep using (Response; use-forces-contraction)
open Response
import Wall1.SlotDelivery as D
import Wall1.SlotRoutes as R

-- Small syntax of clients on two open seeds. The clients can project,
-- reapply the native constant recursor, use the admitted computation
-- at the point with a constant small motive, and substitute two results.
-- This is a lower bound on usable programs. It does not classify all
-- kernel terms or claim that such a program is an activated requirement.
data Term : Set where
  first second : Term
  constant beta : Term → Term
  plug : Term → Term → Term → Term

module Client {U : Set} {u : U} (response : Response U u) where
  run : Term → D.Read
  run first X p = proj₁ p
  run second X p = proj₂ p
  run (constant t) X p = (λ (_ : U) → run t X p) u
  run (beta t) X p = use response (λ _ → X) (run t X p) u
  run (plug t l r) X p = run t X (run l X p , run r X p)

  step : ∀ t X p → run (beta t) X p ≡ run t X p
  step t X p = compute response (λ _ → X) (run t X p)

  -- Substitution uniformity is a consequence of the specified
  -- computation at the point, even for an opaque realization.
  uniform : ∀ t → D.Uniform (run t)
  uniform first A B h p = refl
  uniform second A B h p = refl
  uniform (constant t) = uniform t
  uniform (beta t) A B h p = trans (step t B (D.map h p))
    (trans (uniform t A B h p) (sym (cong h (step t A p))))
  uniform (plug t l r) A B h p =
    trans (cong (run t B) (D.pair (uniform l A B h p) (uniform r A B h p)))
          (uniform t A B h (run l A p , run r A p))

  -- The new computation is one implementation of readback. A native
  -- constant function at the same two open inputs already suffices.
  native published : R.Contract
  native = R.certify (run (constant second)) (uniform (constant second)) D.trial
  published = R.certify (run (beta second)) (uniform (beta second))
              ((D.shared , D.old) , refl , step second D.Variable (D.shared , D.old))

  -- Each use can select either input. A common active output at all
  -- seed assignments would collapse the entire supplied value type.
  distinct : ∀ X (b c : X) → ¬ (b ≡ c) →
    ¬ (run (beta first) X (b , c) ≡ run (beta second) X (b , c))
  distinct X b c ne h = ne (trans (sym (step first X (b , c)))
                                   (trans h (step second X (b , c))))

  -- Specialize the whole derivation. Once two reusable records can
  -- be supplied, the two route programs are observationally apart.
  -- No assumption that the policy exposes these routes as paths.
  module Outputs (X : Set) (r s : X) (ne : ¬ (r ≡ s)) where
    module Net = R.Cycle published published published X
    module Test = Net.Test r s ne
    module Base = R.Cycle native native native X

    same-action : ∀ p → to Base.direct p ≡ to Net.direct p
    same-action p = refl

    detected : ¬ (run (beta first) X (to Net.direct (r , s)) ≡
                  run (beta first) X (to Net.via (r , s)))
    detected eq = ne (sym (trans (sym (step first X (s , r)))
                                 (trans eq (step first X (r , s)))))

  -- If the only value type available is the original owner itself,
  -- the linked response supplies a contraction. The routes coincide.
  module Owner = R.Cycle published published published U
  thin : ∀ x y → _≡_ {A = U} x y
  thin x y = trans (sym (center x)) (center y)
    where center = use-forces-contraction (use response)

  no-separation : ∀ p → to Owner.direct p ≡ to Owner.via p
  no-separation = Owner.thin thin
