{-# OPTIONS --safe --without-K #-}

-- A total raw tape for finite, varying, inhabited binary menus.
-- The ambient type theory verifies the evaluator. No proof is an input
-- to the raw evaluation algorithm.
module RecordGeometry.LiveTape where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc)

data Empty : Set where

data _<_ : Nat → Nat → Set where
  base : ∀ {n} → zero < suc n
  next : ∀ {i n} → i < n → suc i < suc n

self : ∀ i → i < suc i
self zero = base
self (suc i) = next (self i)

back : ∀ {x y : Bool} → x ≡ y → y ≡ x
back refl = refl

Tape = List Bool

readBit : Tape → Nat → Bool
readBit [] _ = false
readBit (b ∷ w) zero = b
readBit (b ∷ w) (suc i) = readBit w i

tab : Nat → (Nat → Bool) → Tape
tab zero f = []
tab (suc n) f = f zero ∷ tab n (λ i → f (suc i))

beta : ∀ n f i → i < n → readBit (tab n f) i ≡ f i
beta (suc n) f zero base = refl
beta (suc n) f (suc i) (next p) = beta n (λ j → f (suc j)) i p

data Menu : Set where
  free : Menu
  ban : Bool → Menu

flip : Bool → Bool
flip true = false
flip false = true

OK : Menu → Bool → Set
OK free b = b ≡ b
OK (ban a) b = b ≡ flip a

choose : Menu → Bool → Bool
choose free b = b
choose (ban a) b = flip a

safe : ∀ m b → OK m (choose m b)
safe free b = refl
safe (ban a) b = refl

keeps : ∀ m b → OK m b → choose m b ≡ b
keeps free b _ = refl
keeps (ban a) b p = back p

eval : (Nat → Menu) → Tape → Nat → Bool
eval m w i = choose (m i) (readBit w i)

total : ∀ m w i → OK (m i) (eval m w i)
total m w i = safe (m i) (readBit w i)

represents : ∀ n m f i → i < n → OK (m i) (f i) →
             eval m (tab n f) i ≡ f i
represents n m f i p a rewrite beta n f i p = keeps (m i) (f i) a

transportOK : ∀ {m a b} → a ≡ b → OK m a → OK m b
transportOK refl p = p

impossible : ∀ b → OK (ban b) b → Empty
impossible false ()
impossible true ()

-- Stage n discloses a public constraint for each old slot i < n.
-- Each stage has some correct finite tape. A coherent service also
-- has to keep the raw committed bits fixed at every later stage.
module Stages (menu : Nat → Nat → Menu) where
  Valid : Nat → Tape → Set
  Valid n w = ∀ i → i < n → OK (menu n i) (readBit w i)

  snapshot : Nat → Tape
  snapshot n = tab n (eval (menu n) [])

  finite : ∀ n → Valid n (snapshot n)
  finite n i p = transportOK {m = menu n i}
    (back (beta n (eval (menu n) []) i p)) (total (menu n) [] i)

  record Live : Set where
    field
      page : Nat → Tape
      valid : ∀ n → Valid n (page n)
      stable : ∀ n i → i < n → readBit (page n) i ≡ readBit (page (suc i)) i

  record Policy : Set where
    field
      bit : Nat → Bool
      honors : ∀ n i → i < n → OK (menu n i) (bit i)

  extract : Live → Policy
  extract l = record
    { bit = λ i → readBit (page (suc i)) i
    ; honors = λ n i p → transportOK {m = menu n i} (stable n i p) (valid n i p)
    } where open Live l

  realize : Policy → Live
  realize s = record
    { page = λ n → tab n bit
    ; valid = λ n i p → transportOK {m = menu n i}
                       (back (beta n bit i p)) (honors n i p)
    ; stable = same
    }
    where
    open Policy s
    same : ∀ n i → i < n → readBit (tab n bit) i ≡ readBit (tab (suc i) bit) i
    same n i p rewrite beta n bit i p | beta (suc i) bit i (self i) = refl

  -- If every initially allowed commitment stays good, even the
  -- fixed default bit followed by menu correction produces a service.
  enduring : (∀ n i b → i < n → OK (menu (suc i) i) b → OK (menu n i) b) → Live
  enduring keep = realize record
    { bit = λ i → choose (menu (suc i) i) false
    ; honors = λ n i p → keep n i _ p (safe (menu (suc i) i) false)
    }

  -- A named finite witness suffices. We do not assume all Agda
  -- functions have machine indices or assert that no abstract path exists.
  excluded : ∀ (l : Live) e n → e < n →
             menu n e ≡ ban (Policy.bit (extract l) e) → Empty
  excluded l e n p seen = clash (Policy.honors (extract l) n e p)
    where
    b = Policy.bit (extract l) e
    clash : OK (menu n e) b → Empty
    clash ok rewrite seen = impossible b ok

-- A shared public observation cannot meet disjoint obligations by
-- being given a longer code if that code factors through the observation.
hidden : ∀ {H O : Set} (obs : H → O) (answer : O → Bool) (a b : H) →
         obs a ≡ obs b → OK (ban true) (answer (obs a)) →
         OK (ban false) (answer (obs b)) → Empty
hidden obs answer a b eq pa pb = apart (answer (obs b)) (move pa) pb
  where
  move : OK (ban true) (answer (obs a)) → OK (ban true) (answer (obs b))
  move x rewrite eq = x
  apart : ∀ x → x ≡ false → x ≡ true → Empty
  apart false _ ()
  apart true () _
