{-# OPTIONS --safe --without-K #-}

module Wall1.SlotRoutes where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst)
open import LawV2.SelfContainmentGenerativity
  using (⊥; ¬_; _×_; _,_; _⊎_; inl; inr; sym; trans; cong; Iso)
open Iso
open _×_ using (proj₁; proj₂)
import Wall1.SlotDelivery as D
open import Wall1.Reconciliation using (module Pair; reverse; _then_)
open import Wall1.Commitment using (System; Strict; module Reach)
import Wall1.SnapshotExchange as Snap
import Agda.Builtin.Nat as N

-- An edge can use any readback and its own generic trial. No forward
-- link or action is an input. Each site presents two named positions.
record Contract : Set₁ where
  constructor certify
  field
    read : D.Read
    uniform : D.Uniform read
    possible : D.Request.Generic read
  module R = D.Request read
  module Answer = R.Solved uniform possible

canonical : Contract
canonical = certify D.second D.valid D.trial

-- A = (i,j), B = (j,k), C = (k,i). The overlap comes first in
-- each destination pair. Reverse traversal uses the derived inverse.
module Cycle (ab bc ca : Contract) (X : Set) where
  module AB = Contract ab
  module BC = Contract bc
  module CA = Contract ca
  Slot = D.Pair X
  open Pair Slot Slot

  direct via loop : Link
  direct = AB.Answer.action X
  via = reverse (CA.Answer.action X) then reverse (BC.Answer.action X)
  loop = direct then BC.Answer.action X then CA.Answer.action X

  -- The equations apply to EVERY successful implementation, not
  -- just the chosen representatives of the derived isomorphisms.
  local-unique : ∀ (p q : Slot) → AB.R.Answers p q → q ≡ to direct p
  local-unique = AB.Answer.forced

  around : ∀ (p q r s : Slot) → AB.R.Answers p q → BC.R.Answers q r →
           CA.R.Answers r s → s ≡ to loop p
  around p q r s a b c =
    trans (CA.Answer.forced r s c) (cong (to (CA.Answer.action X))
      (trans (BC.Answer.forced q r b) (cong (to (BC.Answer.action X)) (local-unique p q a))))

  Global : Slot → Set
  Global p = Σ Slot (λ q → Σ Slot (λ r →
    AB.R.Answers p q × BC.R.Answers q r × CA.R.Answers r p))

  diagonal : ∀ p → Global p → proj₁ p ≡ proj₂ p
  diagonal p (q , r , a , b , c) = cong proj₁ (around p q r p a b c)

  constant : ∀ x → Global (x , x)
  constant x = (x , x) , (x , x) ,
    (refl , AB.Answer.forced-read X (x , x)) ,
    (refl , BC.Answer.forced-read X (x , x)) ,
    (refl , CA.Answer.forced-read X (x , x))

  -- Route-specific readback restores the entire starting pair.
  returns : ∀ (g : Link) p → from g (to g p) ≡ p
  returns = from-to

  -- A single decoder of the first old slot, without knowing the
  -- route, works for all inputs only if the value type is thin.
  erase-route : (recover : Slot → X) →
    ((p : Slot) → recover (to direct p) ≡ proj₁ p) →
    ((p : Slot) → recover (to via p) ≡ proj₁ p) → (x y : X) → x ≡ y
  erase-route recover a b x y = trans (sym (a (x , y))) (b (y , x))

  -- Permission here means the two routes are executable as programs.
  -- In particular, a composed program is not required to satisfy
  -- the DIRECT edge's overlap equation on every inherited name.
  allow : Slot → Link → Set
  allow _ f = Pointwise f direct ⊎ Pointwise f via

  module Test (x y : X) (ne : ¬ (x ≡ y)) where
    p : Slot
    p = x , y
    q : Slot
    q = to direct p
    module M = Policy.At allow p q

    motion : ¬ (to loop p ≡ p)
    motion e = ne (sym (cong proj₁ e))

    difference : ¬ (to via p ≡ q)
    difference e = ne (cong proj₁ e)

    split : M.Split
    split = M.split (direct , inl (λ _ → refl)) (via , inr (λ _ → refl)) refl difference

    diagram = M.Split.diagram split

    -- The two composite programs differ. They cannot be simultaneous
    -- interpretations of a single, fixed port-preserving identification.
    incompatible : ¬ AB.R.Answers p (to via p)
    incompatible ok = ne (proj₁ ok)

    no-global : ¬ Global p
    no-global triple = ne (diagonal p triple)

  -- A one-element owner can satisfy every agreement without motion.
  thin : (∀ x y → _≡_ {A = X} x y) → (p : Slot) → to direct p ≡ to via p
  thin h (x , y) = D.pair (h y x) (h x y)

-- Two retained public outputs, at one prefix, are sufficient to run
-- the test. There is no step prescribing a target address.
module FromHistory (S : System) (strict : Strict S) {n m} {h k l : System.H S}
                   (t : Reach.Steps S (N.suc n) h k) (u : Reach.Steps S (N.suc m) k l)
                   (X : Set) (publish : Snap.Record S l → X) where
  module B = Snap.Births S strict t u
  module With (distinguished : ¬ (publish B.early ≡ publish B.late)) (ab bc ca : Contract) where
    module Net = Cycle ab bc ca X
    module Result = Net.Test (publish B.early) (publish B.late) distinguished
    diagram = Result.diagram
