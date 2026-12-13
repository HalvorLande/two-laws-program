{-# OPTIONS --safe --without-K #-}

module Wall1.BoundaryScope where

-- Three readings of the same interface. A currently available
-- comparison can be withdrawn. A published local promise can persist.
-- A pinned address in the common history restricts the recoding group.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.SelfContainmentGenerativity
  using (⊥; ¬_; ⊤; tt; trans; cong; sym; subst; _×_; _,_; _⊎_; inl; inr; Iso)
open Iso
open import Wall1.Commitment using (module Reach)
open import Wall1.IndependentFork
open import Wall1.Reconciliation using (identity; _then_; module Pair)
open import Wall1.OccludedReceipt using (module Forked)
import Wall1.PrivateFrames as Relay
import Wall1.TwoPins as Two
open Pair Bool Bool
open Reach using (Steps; stop; step)

prefix : Bool → World
prefix x = world (locked x) free

first : ∀ x → Steps arena 1 initial (prefix x)
first x = step (local L x , tt) stop

second : ∀ x y → Steps arena 1 (prefix x) (prepared x y)
second x y = step (local R y , tt) stop

-- The very same actual left view before and after the remote commitment.
unchanged : ∀ x y → cell (prefix x) L ≡ cell (prepared x y) L
unchanged x y = refl

-- Conditional persistence of a named old authorization.
-- Completeness is required only at the earlier history, and soundness
-- only after the private update. No post-update refusals are required.
module Certificates (x : Bool) (old : Link → Set)
                    (allow : Bool → Link → Set) (issued : Cell → Link → Set)
                    (publish : (f : Link) → old f → issued (cell (prefix x) L) f)
                    (honor : ∀ y f → issued (cell (prepared x y) L) f → allow y f) where
  keep : ∀ y f → old f → allow y f
  keep y f ok = honor y f (subst (λ v → issued v f) (unchanged x y) (publish f ok))

  -- One old named proposal, issued publicly. Earlier permissions
  -- elsewhere may even be incomplete. Only one publication is used.
  module Single (cov : Policy.Covariant allow) (f : Link) (ok : old f) where
    module F = Forked x
    module C = F.Apply allow cov

    ticket : C.S.Receipt Cell F.local-view
    ticket = record
      { issued = λ v → issued v f
      ; slot = λ _ → to f x
      ; honor = λ y p → f , honor y f p
      ; delivers = λ _ _ → refl }

    forced : (y : Bool) → Policy.At.Split allow x y
    forced = C.at-every-pin ticket (publish f ok)

-- All maps remain available while either site is uncommitted. After
-- both private acts the only retained maps align the two local pins.
module Withdrawal where
  permit : World → Link → Set
  permit (world free _) _ = ⊤
  permit (world (locked _) free) _ = ⊤
  permit (world (locked x) (locked y)) f = Hit x y f

  compare : (u v : Bool) → (u ≡ v) ⊎ ¬ (u ≡ v)
  compare false false = inl refl
  compare true true = inl refl
  compare false true = inr (λ ())
  compare true false = inr (λ ())

  decide : ∀ h f → permit h f ⊎ ¬ permit h f
  decide (world free _) f = inl tt
  decide (world (locked _) free) f = inl tt
  decide (world (locked x) (locked y)) f = compare (to f x) y

  covariant : ∀ (e : Site → Link) h f g →
    ((u : Bool) → to (e R) (to f u) ≡ to g (to (e L) u)) →
    permit h f → permit (Rename.image e h) g
  covariant e (world free _) f g sq _ = tt
  covariant e (world (locked _) free) f g sq _ = tt
  covariant e (world (locked x) (locked y)) f g sq p =
    trans (sym (sq x)) (cong (to (e R)) p)

  old : ∀ x f → permit (prefix x) f
  old x f = tt

  lost : ∀ x → ¬ permit (prepared x (Two.flip x)) identity
  lost x p = Two.moved x (sym p)

  survives : ∀ x y → permit (prepared x y) (Relay.relay x y)
  survives = Relay.hits

  facts-stay : ∀ x y → Retained (prepared x y) (local L x)
  facts-stay x y = retained (local L x) (second x y) refl

  -- No issuer can cover the earlier approval even of identity and
  -- guarantee it at every unobserved later target choice.
  impossible : (x : Bool) (issue : Cell → Set) → issue (cell (prefix x) L) →
    ((y : Bool) → issue (cell (prepared x y) L) → permit (prepared x y) identity) → ⊥
  impossible x issue ok guarantee = lost x (guarantee (Two.flip x) ok)

module Address (x : Bool) where
  -- A freely supplied address may be relabeled together with a request.
  -- The local wire uses only the requested address, never the private y.
  send : Bool → Link
  send z = Relay.relay x z

  module Input where
    allow : Bool → Link → Set
    allow y f = Σ Bool (λ z → Hit x z f)

    covariant : Policy.Covariant allow
    covariant b y f g sq (z , p) = to b z , trans (sym (sq x)) (cong (to b) p)

    module C = Certificates x (λ _ → ⊤) allow (λ _ _ → ⊤)
      (λ _ _ → tt) (λ y f _ → to f x , refl)

    -- A named request is given externally and is an argument of the
    -- protocol. The entire family of requests is equivariant.
    module Request (z : Bool) where
      module R = C.Single covariant (send z) tt

      delivered : to (send z) x ≡ z
      delivered = Relay.hits x z

      both : (y : Bool) → Policy.At.Split allow x y
      both = R.forced

    natural : (a b : Link) (z u : Bool) →
      to b (to (send z) u) ≡ to (Relay.relay (to a x) (to b z)) (to a u)
    natural a b z u = Relay.natural a b x z u

  module Ledger (z : Bool) where
    -- z now belongs to the history. Changing z changes the question.
    allow : Bool → Link → Set
    allow y f = Hit x z f

    module P = Policy allow

    blind : P.Blind
    blind y v f ok = ok

    possible : (y : Bool) → P.At.Op x y
    possible y = send z , Relay.hits x z

    single : (y : Bool) (m n : P.At.Op x y) → Same x y (fst m) (fst n)
    single y (f , p) (g , q) = stable-suffices {f} {g}
      (Two.determined x z f g (trans (Two.agree _ _ p) (sym (Two.agree _ _ q)))) x y

    no-split : (y : Bool) → ¬ P.At.Split x y
    no-split y s = P.At.Split.inequivalent s (single y (P.At.Split.meet s) (P.At.Split.apart s))

    respects-ledger : (b : Link) → to b z ≡ z → (y : Bool) (f g : Link) →
      ((u : Bool) → to b (to f u) ≡ to g u) → allow y f → allow (to b y) g
    respects-ledger b fixes y f g sq p = trans (sym (sq x)) (trans (cong (to b) p) fixes)

    not-full-covariance : ¬ P.Covariant
    not-full-covariance cov = Two.moved z
      (trans (sym (cong Two.flip (Relay.hits x z)))
        (cov Two.swap z (send z) (send z then Two.swap) (λ _ → refl) (Relay.hits x z)))
