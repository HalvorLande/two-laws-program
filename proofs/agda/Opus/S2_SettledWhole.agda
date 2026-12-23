{-# OPTIONS --safe --without-K #-}

-- Sprint 2, turn 1. Three small facts about wholes and parts.
--
-- 1. If a whole is nothing but a pair of parts, a settled whole has settled
--    parts. So "the whole is settled, a part is open" already excludes every
--    world whose wholes are pairs.
-- 2. It does not give quantum theory. Here is a finite world without numbers,
--    odds or angles, in which the whole is settled and each part is open for
--    each of its three questions.
-- 3. "No difference stays hidden for ever" does not imply "every difference
--    shows at once when the parts compare notes". The second is local
--    tomography. The first is all that the identity of indiscernibles gives.
--
-- The physical reading is not machine-checked.
module Opus.S2_SettledWhole where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)

data ⊥ : Set where

¬_ : Set → Set
¬ A = A → ⊥

infixr 4 _×_
_×_ : Set → Set → Set
A × B = Σ A λ _ → B

cong : {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

------------------------------------------------------------------------
-- 1. Wholes that are pairs

-- What is still possible, as a predicate on points.
Possible : Set → Set₁
Possible X = X → Set

Settled : {X : Set} → Possible X → Set
Settled {X} w = Σ X λ x → w x × (∀ y → w y → y ≡ x)

Open : {X : Set} → Possible X → Set
Open {X} w = Σ X λ x → Σ X λ y → w x × w y × ¬ (x ≡ y)

-- What is possible for the left part when the right part is ignored.
left : {A B : Set} → Possible (Σ A λ _ → B) → Possible A
left {A} {B} w a = Σ B λ b → w (a , b)

parts-settled : {A B : Set} (w : Possible (Σ A λ _ → B)) →
  Settled w → Settled (left w)
parts-settled w ((a , b) , here , only) =
  a , (b , here) , λ a' p → cong fst (only (a' , fst p) (snd p))

settled-not-open : {X : Set} (w : Possible X) → Settled w → ¬ Open w
settled-not-open w (x , _ , only) (y , z , wy , wz , y≢z) with only y wy | only z wz
... | refl | refl = y≢z refl

-- The whole settled and a part open: impossible when wholes are pairs.
no-pair-world : {A B : Set} (w : Possible (Σ A λ _ → B)) →
  Settled w → ¬ Open (left w)
no-pair-world w s = settled-not-open (left w) (parts-settled w s)

------------------------------------------------------------------------
-- 2. A world without numbers: vectors over {0,1} with 1 + 1 = 0

_+_ : Bool → Bool → Bool
false + b = b
true + false = true
true + true = false

_·_ : Bool → Bool → Bool
false · _ = false
true · b = b

-- The three questions a part can be asked. Each has two answers. An answer
-- is a row vector (p , q); it is possible when it does not vanish.
data Question : Set where
  q₁ q₂ q₃ : Question

row : Question → Bool → Bool × Bool
row q₁ false = true , false
row q₁ true = false , true
row q₂ false = true , true
row q₂ true = false , true
row q₃ false = true , true
row q₃ true = true , false

-- A state of the whole: one definite 2 × 2 table.
Whole : Set
Whole = Bool → Bool → Bool

-- The left part is asked a question. What remains for the right part?
rest : Whole → Question → Bool → Bool × Bool
rest w q a = part false , part true
  where
  part : Bool → Bool
  part b = (fst (row q a) · w false b) + (snd (row q a) · w true b)

data Nonzero : Bool × Bool → Set where
  first : ∀ {b} → Nonzero (true , b)
  second : ∀ {a} → Nonzero (a , true)

Answer : Whole → Question → Possible Bool
Answer w q a = Nonzero (rest w q a)

-- The table 01 + 10.
linked : Whole
linked false b = b
linked true false = true
linked true true = false

differ : ¬ (false ≡ true)
differ ()

every-question-open : ∀ q → Open (Answer linked q)
every-question-open q₁ = false , true , second , first , differ
every-question-open q₂ = false , true , first , first , differ
every-question-open q₃ = false , true , first , second , differ

-- Control: a table that is a product has a question with one answer only.
product : Whole
product false false = true
product false true = false
product true _ = false

product-has-settled-question : Settled (Answer product q₁)
product-has-settled-question = false , first , only
  where
  only : ∀ y → Answer product q₁ y → y ≡ false
  only false _ = refl
  only true ()

------------------------------------------------------------------------
-- 3. Hidden now, visible later

record Moving : Set₁ where
  field
    State Report : Set
    report : State → Report
    move : State → State

  after : Nat → State → State
  after zero s = s
  after (suc n) s = after n (move s)

  -- Equal reports now mean equal states.
  AtOnce : Set
  AtOnce = ∀ s t → report s ≡ report t → s ≡ t

  -- Equal reports now and for ever mean equal states.
  NeverHidden : Set
  NeverHidden = ∀ s t → (∀ n → report (after n s) ≡ report (after n t)) → s ≡ t

  at-once-enough : AtOnce → NeverHidden
  at-once-enough now s t same = now s t (same zero)

-- Two parts report one bit each. A third bit belongs to the pair only. One
-- move brings it into the first report, as one gate does in real quantum
-- theory (Y⊗Y becomes −X⊗Z).
pair-bit : Moving
pair-bit = record
  { State = Bool × (Bool × Bool)
  ; Report = Bool × Bool
  ; report = λ s → fst s , fst (snd s)
  ; move = λ s → snd (snd s) , (fst s , fst (snd s)) }

module P = Moving pair-bit

not-at-once : ¬ P.AtOnce
not-at-once now with now (false , (false , false)) (false , (false , true)) refl
... | ()

never-hidden : P.NeverHidden
never-hidden (a , (b , c)) (a' , (b' , c')) same =
  join (cong fst (same zero)) (cong snd (same zero)) (cong fst (same (suc zero)))
  where
  join : a ≡ a' → b ≡ b' → c ≡ c' → (a , (b , c)) ≡ (a' , (b' , c'))
  join refl refl refl = refl
