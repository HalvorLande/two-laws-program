{-# OPTIONS --safe --without-K #-}

-- Constructive form of the task-specific obstruction. Quantify only
-- over reachable observations. No excluded middle or choice principle.
module RecordGeometry.FiberReply where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat; zero; suc)

data Empty : Set where

module Access {H O R : Set} (obs : H → O) (OK : H → R → Set) where
  record Service : Set where
    constructor serve
    field
      answer : O → R
      valid : ∀ h → OK h (answer (obs h))

  record Meet (o : O) : Set where
    constructor common
    field
      reply : R
      all : ∀ h → obs h ≡ o → OK h reply

  toMeet : Service → ∀ o → Meet o
  toMeet (serve ans ok) o = common (ans o) agree
    where
    agree : ∀ h → obs h ≡ o → OK h (ans o)
    agree h refl = ok h

  fromMeet : (∀ o → Meet o) → Service
  fromMeet m = serve (λ o → Meet.reply (m o))
                      (λ h → Meet.all (m (obs h)) h refl)

  fails : ∀ o → (Meet o → Empty) → Service → Empty
  fails o bad s = bad (toMeet s o)

  -- A message may depend on the history. The public readout remains
  -- available. No requirement that the message describe a whole frame.
  record Assisted (M : Set) : Set where
    constructor send
    field
      encode : H → M
      decode : O → M → R
      valid : ∀ h → OK h (decode (obs h) (encode h))

  record Cover (M : Set) (o : O) : Set where
    constructor cover
    field
      menu : M → R
      select : ∀ h → obs h ≡ o → M
      hits : ∀ h (p : obs h ≡ o) → OK h (menu (select h p))

  toCover : ∀ {M} → Assisted M → ∀ o → Cover M o
  toCover (send enc dec ok) o = cover (dec o) (λ h _ → enc h) hit
    where
    hit : ∀ h → obs h ≡ o → OK h (dec o (enc h))
    hit h refl = ok h

  fromCover : ∀ {M} → (∀ o → Cover M o) → Assisted M
  fromCover c = send (λ h → Cover.select (c (obs h)) h refl)
                     (λ o → Cover.menu (c o))
                     (λ h → Cover.hits (c (obs h)) h refl)

-- Same colliding readout, opposite verdicts.
blind : Bool → Bool
blind _ = false

module Quiet = Access blind (λ _ r → r ≡ false)
module Recall = Access blind (λ h r → h ≡ r)

works : Quiet.Service
works = Quiet.serve (λ _ → false) (λ _ → refl)

same : ∀ {b : Bool} → false ≡ b → true ≡ b → Empty
same refl ()

blocked : Recall.Service → Empty
blocked (Recall.serve ans ok) = same (ok false) (ok true)

repair : Recall.Assisted Bool
repair = Recall.send (λ h → h) (λ _ b → b) (λ _ → refl)

-- Strengthen the length guarantee: n is tied to the actual tape.
module Extend (Legal : List Bool → Set) (root : Legal [])
              (advance : ∀ p → Legal p → Bool)
              (kept : ∀ p ok → Legal (advance p ok ∷ p)) where
  size : List Bool → Nat
  size [] = zero
  size (_ ∷ p) = suc (size p)

  record Page (n : Nat) : Set where
    constructor page
    field
      word : List Bool
      good : Legal word
      exact : size word ≡ n

  build : ∀ n → Page n
  build zero = page [] root refl
  build (suc n) with build n
  ... | page w ok eq = page (advance w ok ∷ w) (kept w ok) (step eq)
    where
    step : ∀ {a b} → a ≡ b → suc a ≡ suc b
    step refl = refl

  tail : List Bool → List Bool
  tail [] = []
  tail (_ ∷ p) = p

  retained : ∀ n → tail (Page.word (build (suc n))) ≡ Page.word (build n)
  retained n with build n
  ... | page w ok eq = refl
