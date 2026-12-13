{-# OPTIONS --safe --without-K #-}

module Wall1.OriginLock where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import LawV2.SelfContainmentGenerativity using (⊥; ¬_; ⊤; tt; Iso; iso)
open import Wall1.OriginHandoff
open import Wall1.ReverseOrder
open import Wall1.Commitment using (module Reach)
import Wall1.IndependentFork as F

-- Two genuinely separate acts in the old model. Bits name
-- presentations in this experiment, not publicly distinct answers.
opened = F.prepared false true
consumer-first : Reach.Steps F.arena 2 F.initial opened
consumer-first = F.left-first false true
producer-first : Reach.Steps F.arena 2 F.initial opened
producer-first = F.right-first false true

idB : Iso Bool Bool
idB = iso (λ x → x) (λ x → x) (λ _ → refl) (λ _ → refl)

change : F.Site → Iso Bool Bool
change F.L = idB
change F.R = iso Controls.flip Controls.flip Controls.twice Controls.twice

module FlipRight = F.Rename change

-- This recodes the fork record. Whether it acts on the augmented
-- record with a consumer and a public computation is the open premise.
producer-only : FlipRight.image (F.prepared false false) ≡ opened
producer-only = refl

-- A seal fixes its port even if the private context subsequently grows.
-- The graph interface on the new context exposes just these two ports.
module Test {X : Set} (d a b : Tree X) where
  slot : Bool → Tree X
  slot false = node rigid d (node call a b)
  slot true  = node rigid d b

  forward : slot false ⇒ slot true
  forward = under stay drop

  -- Flexible draft. Use the already computed presentation for both.
  Plan : Bool → Set
  Plan c = Σ (slot false ⇒ slot c) (λ _ → slot true ⇒ slot c)

  solitary : Plan true
  solitary = forward , stay

  -- A second site can also prepare a compatible pair in advance.
  coordinated : Reach.Steps F.arena 2 F.initial (F.prepared true true)
  coordinated = F.right-first true true

  -- One owner bound by the earlier port loses exactly the same freedom.
  bound-alone : ¬ Plan false
  bound-alone (_ , p) = no-return p

  -- Changing consumer and producer is a legitimate escape only while
  -- the corresponding interfaces may be edited.
  Locked : F.World → Set
  Locked h = Σ Bool (λ c → Σ Bool (λ p →
             Σ (F.Retained h (F.local F.L c)) (λ _ →
             Σ (F.Retained h (F.local F.R p)) (λ _ → slot p ⇒ slot c))))

  blocked : ¬ Locked opened
  blocked (.false , .true , refl , refl , e) = no-return e

  -- Arbitrary leaf substitutions model private data in the fixed
  -- ports. The public family head is retained as a rigid application.
  persists : {Y : Set} (f : X → Tree Y) →
             ¬ (plug f (slot true) ⇒ plug f (slot false))
  persists f = no-return

  module Law = Controls.Free
  Answer : ⊤ → Pair Bool → Set
  Answer _ (slots c p) = slot p ⇒ slot c

  -- Conditional only on independent port changes being admissible
  -- on the enriched request. Direct licenses by themselves are easy.
  direct : ∀ i → Answer tt (slots i i)
  direct _ = stay

  module Refusal (p : Law.Policy) where
    module S = Law.Service p ⊤ Answer
    impossible : ¬ S.Honored
    impossible = S.obstruction tt (slots false true) Controls.must no-return

  -- Equivalent readings can also be served by returning a normalized
  -- public result if delivery to the original slot is not promised.
  normalized : ∀ i → slot i ⇒ slot true
  normalized false = forward
  normalized true = stay

  -- Alternative protocol for the same two sites. A result at a common
  -- representative is public. Both parties retain their original data.
  common : ∀ c p → Σ (slot c ⇒ slot true) (λ _ → slot p ⇒ slot true)
  common c p = normalized c , normalized p

-- Symmetric conversion of a fixed computation, without adding any term
-- former. Model the judgmental reading separately from directed replay.
module Conversion {T W : Set} (_≈_ : T → T → Set) (Has : W → T → Set)
                  (symmetry : ∀ {x y} → x ≈ y → y ≈ x)
                  (convert : ∀ {d x y} → x ≈ y → Has d x → Has d y) where
  same-evidence : ∀ {A B d} → A ≈ B → Has d B → Has d A
  same-evidence eq = convert (symmetry eq)

  round : ∀ {A B d} → A ≈ B → Has d B → Has d B
  round eq t = convert eq (same-evidence eq t)
