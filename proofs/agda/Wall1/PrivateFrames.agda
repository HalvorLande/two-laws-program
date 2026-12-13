{-# OPTIONS --safe --without-K #-}

module Wall1.PrivateFrames where

-- One passive relay at the completed pairs of IndependentFork.
-- The wire has a shared meaning: true denotes the marked position.
-- There is no shared name for either private position. This convention
-- and the command vocabulary are inputs, not consequences of occlusion.
open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Sigma using (fst; snd; _,_)
open import LawV2.SelfContainmentGenerativity
  using (⊥; ¬_; ⊤; tt; trans; cong; sym; Iso; iso)
open import Wall1.Reconciliation using (_then_; reverse; module Pair)
open import Wall1.TwoPins using (equal; yes; agree; separates; same-answer; determined; moved; flip)
open Pair Bool Bool
open Iso

-- Both endpoints can execute the same reversible local computation.
-- Its only inputs are the local pin and a local position or wire bit.
twice : ∀ x u → equal x (equal x u) ≡ u
twice false false = refl
twice false true = refl
twice true u = refl

frame : Bool → Link
frame x = iso (equal x) (equal x) (twice x) (twice x)

relay : Bool → Bool → Link
relay x y = frame x then reverse (frame y)

on-wire : ∀ x y u → equal y (to (relay x y) u) ≡ equal x u
on-wire x y u = twice y (equal x u)

hits : ∀ x y → Hit x y (relay x y)
hits x y = separates y (trans (on-wire x y x) (trans (yes x) (sym (yes y))))

-- The coordinate changes at the two endpoints are independent.
natural : (a b : Link) (x y u : Bool) →
  to b (to (relay x y) u) ≡ to (relay (to a x) (to b y)) (to a u)
natural a b x y u = separates (to b y)
  (trans (same-answer b y (to (relay x y) u))
    (trans (on-wire x y u)
      (sym (trans (on-wire (to a x) (to b y) (to a u)) (same-answer a x u)))))

recode : (a b : Link) (x y : Bool) →
  Change x y (relay x y) (to a x) (to b y) (relay (to a x) (to b y))
recode a b x y = change a b refl refl (natural a b x y)

-- All intermediate frames cancel. Even the private positions are
-- transported without route dependence in this model.
compose : ∀ x y z u → to (relay y z) (to (relay x y) u) ≡ to (relay x z) u
compose x y z u = cong (equal z) (on-wire x y u)

roundtrip : ∀ x y u → to (relay y x) (to (relay x y) u) ≡ u
roundtrip x y u = trans (compose x y x u) (twice x u)

-- The only command is available at every pair. Its denotation varies.
-- No external query asking to approve an arbitrary named link is exposed.
data Command : Set where transfer : Command

enabled : Bool → Bool → Command → Set
enabled x y transfer = ⊤

everywhere : ∀ x y c → enabled x y c
everywhere x y transfer = tt

interpret : Bool → Bool → Command → Link
interpret x y transfer = relay x y

-- Which complete bare maps does this command actually implement?
-- Evidence concerns the whole action, independently of its spelling.
Implements : Bool → Bool → Link → Set
Implements x y f = Pointwise f (interpret x y transfer)

sound : ∀ {x y f} → Implements x y f → Hit x y f
sound {x} {y} p = trans (p x) (hits x y)

complete : ∀ {x y f} → Hit x y f → Implements x y f
complete {x} {y} {f} p = determined x y f (relay x y)
  (trans (agree _ _ p) (sym (agree _ _ (hits x y))))

rename : ∀ {x y f u v g} → Change x y f u v g →
         Implements x y f → Implements u v g
rename {x} {y} {f} {u} {v} {g} c p =
  complete {u} {v} {g} (carry c (sound {x} {y} {f} p))

module At (x : Bool) where
  module P = Policy (Implements x)

  covariant : P.Covariant
  covariant b y f g sq p = complete {x} {to b y} {g}
    (Shared.covariant x b y f g sq (sound {x} {y} {f} p))

  possible : (y : Bool) → P.At.Op x y
  possible y = relay x y , (λ u → refl)

  single : (y : Bool) (m n : P.At.Op x y) → Same x y (fst m) (fst n)
  single y (f , p) (g , q) = aligned {x} {y} {f} {g}
    (sound {x} {y} {f} p) (sound {x} {y} {g} q)

  no-split : (y : Bool) → ¬ P.At.Split x y
  no-split y s = P.At.Split.inequivalent s (single y (P.At.Split.meet s) (P.At.Split.apart s))

  changes : ∀ y → ¬ Implements x (flip y) (relay x y)
  changes y p = moved y (trans (sym (sound {x} {flip y} {relay x y} p)) (hits x y))

  not-blind : ¬ P.Blind
  not-blind p = changes x (p x (flip x) (relay x x) (snd (possible x)))

-- A finite sequence of one-way transfers. The sender sees its pin,
-- inputs and sent bits. The receiver sees its pin, received bits and
-- decoded outputs. There is no reply, clock, or externally fixed
-- sender-coordinate challenge disclosed to the receiver.
Word = List Bool

apply : Link → Word → Word
apply f [] = []
apply f (u ∷ us) = to f u ∷ apply f us

wire : Bool → Word → Word
wire x = apply (frame x)

record View : Set where
  constructor view
  field
    local-pin : Bool
    positions : Word
    messages : Word

sender receiver : Bool → Bool → Word → View
sender x y us = view x us (wire x us)
receiver x y us = view y (apply (reverse (frame y)) (wire x us)) (wire x us)

sender-hidden : ∀ x y v us → sender x y us ≡ sender x v us
sender-hidden x y v us = refl

-- Changing the sender's pin and moving its positions to the same
-- relative inputs leaves every message unchanged.
wire-hidden : ∀ x u xs → wire x xs ≡ wire u (apply (relay x u) xs)
wire-hidden x u [] = refl
wire-hidden x u (v ∷ vs) =
  trans (cong (_∷ wire x vs) (sym (on-wire x u v)))
    (cong (to (frame u) (to (relay x u) v) ∷_) (wire-hidden x u vs))

receiver-hidden : ∀ x u y xs → receiver x y xs ≡ receiver u y (apply (relay x u) xs)
receiver-hidden x u y xs =
  cong (λ ws → view y (apply (reverse (frame y)) ws) ws) (wire-hidden x u xs)

-- Any actual trial has another of the same length, with the same
-- local view and opposite remote pin. A predictor must fail on one.
no-target-reading : ∀ x y xs → (predict : View → Bool) →
  predict (sender x y xs) ≡ y →
  predict (sender x (flip y) xs) ≡ flip y → ⊥
no-target-reading x y xs predict p q = moved y (trans (sym q) p)

no-source-reading : ∀ x y xs → (predict : View → Bool) →
  predict (receiver x y xs) ≡ x →
  predict (receiver (flip x) y (apply (relay x (flip x)) xs)) ≡ flip x → ⊥
no-source-reading x y xs predict p q = moved x
  (trans (sym q) (trans (sym (cong predict (receiver-hidden x (flip x) y xs))) p))

-- This stronger observation would rule out the protocol: asking
-- about a fixed externally named map, while keeping the entire sender
-- transcript unchanged. It is absent from the command vocabulary.
no-membership-test : (x : Bool) (xs : Word) (test : View → Link → Set) →
  ((y : Bool) (f : Link) → Implements x y f → test (sender x y xs) f) →
  ((y : Bool) (f : Link) → test (sender x y xs) f → Implements x y f) → ⊥
no-membership-test x xs test expose reflect' =
  At.changes x false (reflect' true f (expose false f (λ u → refl)))
  where f = relay x false

-- Scope check. The wire reveals whether the input is marked.
-- Supplying ONE raw sender-coordinate input alongside its message
-- even recovers the private pin in those coordinates.
known-input : (x u : Bool) → equal u (equal x u) ≡ x
known-input false false = refl
known-input false true = refl
known-input true false = refl
known-input true true = refl
