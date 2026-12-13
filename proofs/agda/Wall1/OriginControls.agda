{-# OPTIONS --safe --without-K #-}

module Wall1.OriginControls where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst)
open import LawV2.SelfContainmentGenerativity
  using (⊥; ¬_; ⊤; tt; inl; inr; cong; trans; sym; Iso; iso-to-inj)
open Iso
open import Wall1.Marginal using (Dec)
open import Wall1.Commitment using (module Reach)
open Reach using (Steps; step; stop)
open import Wall1.IndependentFork
open import Wall1.SnapshotExchange using (Record)
open import Wall1.OriginSites using (module Joint; module Residual)
open import Wall1.OriginBirths using (module History)
open import Wall1.Reconciliation using (identity; module Pair)
import Wall1.PrivateFrames as Relay

-- The two commitments may be made in either order at EVERY x,y.
-- A singleton *public port* can have independent recoding, mixing,
-- literal readback, and no movement. The private facts still differ.
module One where
  module J = Joint {⊤} (λ u → u) (λ u → u) (λ _ _ → ⊤) (λ _ → tt) (λ _ _ → tt)
  module P = J.C.Port J.C.Law.minimal
  serve : P.S.Honored
  serve = P.implement (λ u → u , refl)
  module R = J.Realized J.C.Law.minimal (λ _ _ → tt) tt serve (λ p → p) (λ p → p) tt
  sole : ∀ (x y : Bool) → Record arena (prepared x y) → ⊤
  sole _ _ _ = tt
  flat : ∀ (f : Iso ⊤ ⊤) u → to f u ≡ u
  flat f tt = refl
  no-branch : ¬ R.Same.Full.A.Split
  no-branch = R.rigid

-- Stronger negative control. Preserve actual local distinctions, with
-- a recoding-equivariant delivery rule and exact round trips.
module Live (x y : Bool) where
  f = to (Relay.relay x y)
  module J = Joint f (λ u → u) (λ _ _ → ⊤) (λ _ → tt) (λ _ _ → tt)
  module P = J.C.Port J.C.Law.minimal
  serve : P.S.Honored
  serve = P.implement (J.C.W.honor (to (Relay.relay y x)) (Relay.roundtrip y x))
  module R = J.Realized J.C.Law.minimal (λ _ _ → tt) tt serve
                        (λ p → p) (iso-to-inj (Relay.relay x y)) x
  recode : ∀ (a b : Iso Bool Bool) u →
           to b (f u) ≡ to (Relay.relay (to a x) (to b y)) (to a u)
  recode a b = Relay.natural a b x y
  no-split : ¬ R.Same.Full.A.Split
  no-split = R.rigid
  one-class : ∀ (m n : Relay.At.P.At.Op x x y) →
              Pair.Same Bool Bool x y (fst m) (fst n)
  one-class = Relay.At.single x y

  -- At this same final world, consider a service preserving both
  -- earlier records and exposing the address of their owner.
  left = world (locked x) free
  right = world free (locked y)

  t : Steps arena 1 initial left
  t = step (local L x , tt) stop
  u : Steps arena 1 left (prepared x y)
  u = step (local R y , tt) stop
  t' : Steps arena 1 initial right
  t' = step (local R y , tt) stop
  u' : Steps arena 1 right (prepared x y)
  u' = step (local L x , tt) stop

  Entry = Record arena (prepared x y)

  at-left : Site → Set
  at-left i = i ≡ L

  sound : ∀ (r : Entry) → at-left (owner (fst r)) → Retained left (fst r)
  sound (local L _ , p) _ = p
  sound (local R _ , _) ()

  complete : ∀ (r : Entry) → Retained left (fst r) → at-left (owner (fst r))
  complete (local L _ , _) _ = refl
  complete (local R _ , _) ()

  module B = History arena strict t u (λ r → owner (fst r)) at-left sound complete
  module Service = B.Service (λ z → z) (λ p → p)
  run : Service.P.S.Honored
  run = Service.P.implement (λ z → z , refl)

  testL : ∀ i → Dec (i ≡ L)
  testL L = inl refl
  testL R = inr (λ ())
  testR : ∀ i → Dec (i ≡ R)
  testR L = inr (λ ())
  testR R = inl refl

  -- Keep address-blind alignments, THEN test which address was hit.
  module Marked = Service.Served run (λ _ → tt) refl testL testR
  open Marked public using (ask; choose; retract; transport-data; distinct; unstable)

  -- Require each alignment to preserve the address from the start.
  module Named = Residual (identity {Site}) (λ z → z) L
  named-no-split : ¬ Named.Full.A.Split
  named-no-split s = Named.rigidity (λ p → p) (Named.Full.necessary s)

  -- There is no way to read which site committed first from the
  -- common final state alone. A trace-sensitive question must retain
  -- its reference or be stated relative to an independently named cut.
  no-order : (decode : World → Site) →
             decode (prepared x y) ≡ first-site (left-first x y) →
             decode (prepared x y) ≡ first-site (right-first x y) → ⊥
  no-order decode l r with trans (sym l) r
  ... | ()
