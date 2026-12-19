{-# OPTIONS --safe --without-K #-}
module RecordGeometry.ActuatorMemory where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.List using (List; []; _∷_)

data Empty : Set where

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

chain : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
chain refl q = q

mapEq : ∀ {A B : Set} (f : A → B) {x y} → x ≡ y → f x ≡ f y
mapEq f refl = refl

infixl 5 _⊕_
_⊕_ : Bool → Bool → Bool
false ⊕ b = b
true ⊕ false = true
true ⊕ true = false

-- The goal and predicted wiring determine the action.
command : Bool → Bool → Bool
command guess goal = guess ⊕ goal

plant : Bool → Bool → Bool
plant polarity action = action ⊕ polarity

-- One and the same test request, two unobserved polarities.
no-blind-solution : ∀ a → plant false a ≡ false → plant true a ≡ false → Empty
no-blind-solution false p ()
no-blind-solution true () q

no-stateless : (f : Bool → Bool) →
               (∀ polarity goal → plant polarity (f goal) ≡ goal) → Empty
no-stateless f wins = no-blind-solution (f false) (wins false false) (wins true false)

copy-update : Bool → Bool → Bool
copy-update action echo = action ⊕ echo

-- Predict the echo with the previous model and correct by the error.
learn : Bool → Bool → Bool → Bool
learn guess action echo = guess ⊕ (plant guess action ⊕ echo)

compress : ∀ m a y → learn m a y ≡ copy-update a y
compress false false y = refl
compress false true y = refl
compress true false false = refl
compress true false true = refl
compress true true false = refl
compress true true true = refl

identify : ∀ a p → copy-update a (plant p a) ≡ p
identify false p = refl
identify true false = refl
identify true true = refl

control : ∀ p goal → plant p (command p goal) ≡ goal
control false false = refl
control false true = refl
control true false = refl
control true true = refl

wins-after-probe : ∀ m p a g → plant p (command (learn m a (plant p a)) g) ≡ g
wins-after-probe m p a g rewrite compress m a (plant p a) | identify a p = control p g

-- A one-bit implementation. The external event type tells the machine
-- whether the bit holds the current polarity estimate or pending action.
data Event : Set where
  probe echo test : Bool → Event

record Step : Set where
  constructor out
  field reply next : Bool

step : Bool → Event → Step
step m (probe g) = out (command m g) (command m g)
step a (echo y) = out false (copy-update a y)
step m (test g) = out (command m g) m

-- A literal 12-row table with no prediction subroutine.
table : Bool → Event → Step
table false (probe false) = out false false
table false (probe true)  = out true true
table true  (probe false) = out true true
table true  (probe true)  = out false false
table false (echo false) = out false false
table false (echo true)  = out false true
table true  (echo false) = out false true
table true  (echo true)  = out false false
table false (test false) = out false false
table false (test true)  = out true false
table true  (test false) = out true true
table true  (test true)  = out false true

same : ∀ m i → step m i ≡ table m i
same false (probe false) = refl
same false (probe true) = refl
same true (probe false) = refl
same true (probe true) = refl
same false (echo false) = refl
same false (echo true) = refl
same true (echo false) = refl
same true (echo true) = refl
same false (test false) = refl
same false (test true) = refl
same true (test false) = refl
same true (test true) = refl

-- Adaptive experiment: later events can depend on earlier replies.
data Trial : Set where
  stop : Trial
  ask : Event → (Bool → Trial) → Trial

run : (Bool → Event → Step) → Bool → Trial → List Bool
run f m stop = []
run f m (ask i k) with f m i
... | out b n = b ∷ run f n (k b)

mimic : ∀ t m → run step m t ≡ run table m t
mimic stop m = refl
mimic (ask i k) m rewrite same m i with table m i
... | out b n = mapEq (b ∷_) (mimic (k b) n)

-- For arbitrary port sets, any exact implementation must distinguish
-- calibrated records pointwise. An unlabelled echo additionally forces
-- the pending state to determine both the intercept and its update mask.
module Profiles (Port State : Set) where
  Word = Port → Bool

  idle : (store : Word → State) (query : State → Port → Bool) →
         (∀ w i → query (store w) i ≡ w i) →
         ∀ w v → store w ≡ store v → ∀ i → w i ≡ v i
  idle store query ok w v eq i =
    chain (sym (ok w i)) (chain (mapEq (λ q → query q i) eq) (ok v i))

  predict : Bool → Bool → Bool → Bool
  predict b mask false = b
  predict b mask true = b ⊕ mask

  recover : ∀ b flag → b ⊕ predict b flag true ≡ flag
  recover false flag = refl
  recover true false = refl
  recover true true = refl

  module Pending (store : Word → Word → State)
                 (query : State → Bool → Port → Bool)
                 (legal : Word → Set)
                 (ok : ∀ b mask → legal mask → ∀ y i →
                       query (store b mask) y i ≡ predict (b i) (mask i) y) where

    intercept : ∀ b mask → legal mask → ∀ i → query (store b mask) false i ≡ b i
    intercept b mask valid = ok b mask valid false

    slope : State → Word
    slope q i = query q false i ⊕ query q true i

    address : ∀ b mask → legal mask → ∀ i → slope (store b mask) i ≡ mask i
    address b mask valid i rewrite ok b mask valid false i | ok b mask valid true i =
      recover (b i) (mask i)
