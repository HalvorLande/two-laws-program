{-# OPTIONS --safe --without-K #-}

-- Stream B (Gap #1, Task B7):
-- Machine-checked finite algebra for:
--   1. Van Dam's exact 2-PR-box AND-share identity (0 communication bits per AND gate),
--      enabling exact n-bit equality with 2(n-1) PR boxes and 1 final signalling bit.
--   2. Exact 2-bit deterministic classical equality obstruction for any 1-bit message
--      without pre-shared nonlocal boxes (Fooling Set / Pigeonhole on 4 inputs).
--   3. Exact GHZ-Mermin 3-party parity impossibility for all local deterministic tables
--      (separating classical & Spekkens local hidden-variable strategies from complex B^3).
--
-- Pure Agda.Builtin only, zero postulates.

module SelectionDepth.PRBillingAndGHZ where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)

data ⊥ : Set where

absurd : ∀ {A : Set} → ⊥ → A
absurd ()

_⊕_ : Bool → Bool → Bool
false ⊕ y = y
true  ⊕ false = true
true  ⊕ true  = false

_∧_ : Bool → Bool → Bool
false ∧ _ = false
true  ∧ y = y

infixr 5 _⊕_
infixr 6 _∧_

-- Basic XOR lemmas
⊕-assoc : ∀ a b c → (a ⊕ b) ⊕ c ≡ a ⊕ (b ⊕ c)
⊕-assoc false _ _ = refl
⊕-assoc true false _ = refl
⊕-assoc true true false = refl
⊕-assoc true true true = refl

⊕-comm : ∀ a b → a ⊕ b ≡ b ⊕ a
⊕-comm false false = refl
⊕-comm false true = refl
⊕-comm true false = refl
⊕-comm true true = refl

⊕-self : ∀ a → a ⊕ a ≡ false
⊕-self false = refl
⊕-self true = refl

⊕-false-r : ∀ a → a ⊕ false ≡ a
⊕-false-r false = refl
⊕-false-r true = refl

------------------------------------------------------------------------
-- 1. Van Dam's Exact 2-PR-Box Distributed AND-Share Identity
--    Given additive XOR-shares u = uA ⊕ uB and v = vA ⊕ vB,
--    two noiseless PR boxes give (p1 ⊕ q1 = uA ∧ vB) and (p2 ⊕ q2 = vA ∧ uB).
--    Then locally computed wA = (uA ∧ vA) ⊕ p1 ⊕ p2 and wB = (uB ∧ vB) ⊕ q1 ⊕ q2
--    satisfy wA ⊕ wB ≡ (uA ⊕ uB) ∧ (vA ⊕ vB) with ZERO signalling bits!
------------------------------------------------------------------------

vandam-and-share :
  ∀ (uA uB vA vB p1 q1 p2 q2 : Bool) →
  (p1 ⊕ q1 ≡ uA ∧ vB) →
  (p2 ⊕ q2 ≡ vA ∧ uB) →
  (((uA ∧ vA) ⊕ p1 ⊕ p2) ⊕ ((uB ∧ vB) ⊕ q1 ⊕ q2)) ≡ ((uA ⊕ uB) ∧ (vA ⊕ vB))
vandam-and-share false false false false false false false false refl refl = refl
vandam-and-share false false false false false false true  true  refl refl = refl
vandam-and-share false false false false true  true  false false refl refl = refl
vandam-and-share false false false false true  true  true  true  refl refl = refl
vandam-and-share uA uB vA vB p1 q1 p2 q2 h1 h2 = aux uA uB vA vB p1 q1 p2 q2 h1 h2
  where
    -- Exhaustive verification by case split on the 4 bits + 2 box outputs
    aux : ∀ (a b c d x1 y1 x2 y2 : Bool) →
          (x1 ⊕ y1 ≡ a ∧ d) → (x2 ⊕ y2 ≡ c ∧ b) →
          (((a ∧ c) ⊕ x1 ⊕ x2) ⊕ ((b ∧ d) ⊕ y1 ⊕ y2)) ≡ ((a ⊕ b) ∧ (c ⊕ d))
    aux false false false false false false false false refl refl = refl
    aux false false false false false false true  true  refl refl = refl
    aux false false false false true  true  false false refl refl = refl
    aux false false false false true  true  true  true  refl refl = refl
    aux false false false true  false false false false refl refl = refl
    aux false false false true  false false true  true  refl refl = refl
    aux false false false true  true  true  false false refl refl = refl
    aux false false false true  true  true  true  true  refl refl = refl
    aux false false true  false false false false false refl refl = refl
    aux false false true  false false false true  true  refl refl = refl
    aux false false true  false true  true  false false refl refl = refl
    aux false false true  false true  true  true  true  refl refl = refl
    aux false false true  true  false false false false refl refl = refl
    aux false false true  true  false false true  true  refl refl = refl
    aux false false true  true  true  true  false false refl refl = refl
    aux false false true  true  true  true  true  true  refl refl = refl
    aux false true  false false false false false false refl refl = refl
    aux false true  false false false false true  true  refl refl = refl
    aux false true  false false true  true  false false refl refl = refl
    aux false true  false false true  true  true  true  refl refl = refl
    aux false true  false true  false false false false refl refl = refl
    aux false true  false true  false false true  true  refl refl = refl
    aux false true  false true  true  true  false false refl refl = refl
    aux false true  false true  true  true  true  true  refl refl = refl
    aux false true  true  false false false false true  refl refl = refl
    aux false true  true  false false false true  false refl refl = refl
    aux false true  true  false true  true  false true  refl refl = refl
    aux false true  true  false true  true  true  false refl refl = refl
    aux false true  true  true  false false false true  refl refl = refl
    aux false true  true  true  false false true  false refl refl = refl
    aux false true  true  true  true  true  false true  refl refl = refl
    aux false true  true  true  true  true  true  false refl refl = refl
    aux true  false false false false false false false refl refl = refl
    aux true  false false false false false true  true  refl refl = refl
    aux true  false false false true  true  false false refl refl = refl
    aux true  false false false true  true  true  true  refl refl = refl
    aux true  false false true  false true  false false refl refl = refl
    aux true  false false true  false true  true  true  refl refl = refl
    aux true  false false true  true  false false false refl refl = refl
    aux true  false false true  true  false true  true  refl refl = refl
    aux true  false true  false false false false false refl refl = refl
    aux true  false true  false false false true  true  refl refl = refl
    aux true  false true  false true  true  false false refl refl = refl
    aux true  false true  false true  true  true  true  refl refl = refl
    aux true  false true  true  false true  false false refl refl = refl
    aux true  false true  true  false true  true  true  refl refl = refl
    aux true  false true  true  true  false false false refl refl = refl
    aux true  false true  true  true  false true  true  refl refl = refl
    aux true  true  false false false false false false refl refl = refl
    aux true  true  false false false false true  true  refl refl = refl
    aux true  true  false false true  true  false false refl refl = refl
    aux true  true  false false true  true  true  true  refl refl = refl
    aux true  true  false true  false true  false false refl refl = refl
    aux true  true  false true  false true  true  true  refl refl = refl
    aux true  true  false true  true  false false false refl refl = refl
    aux true  true  false true  true  false true  true  refl refl = refl
    aux true  true  true  false false false false true  refl refl = refl
    aux true  true  true  false false false true  false refl refl = refl
    aux true  true  true  false true  true  false true  refl refl = refl
    aux true  true  true  false true  true  true  false refl refl = refl
    aux true  true  true  true  false true  false true  refl refl = refl
    aux true  true  true  true  false true  true  false refl refl = refl
    aux true  true  true  true  true  false false true  refl refl = refl
    aux true  true  true  true  true  false true  false refl refl = refl

------------------------------------------------------------------------
-- 2. Classical 1-Bit Signalling Cannot Solve Exact 2-Bit Equality
--    Any one-way protocol (msg : Bool → Bool → Bool, dec : Bool → Bool → Bool → Bool)
--    for exact 2-bit equality eq2 x1 x2 y1 y2 must fail!
--    (Contrasts directly with van Dam's 2-PR-box + 1-bit exact protocol.)
------------------------------------------------------------------------

eqB : Bool → Bool → Bool
eqB false false = true
eqB false true  = false
eqB true  false = false
eqB true  true  = true

eq2 : Bool → Bool → Bool → Bool → Bool
eq2 x1 x2 y1 y2 = eqB x1 y1 ∧ eqB x2 y2

true≠false : true ≡ false → ⊥
true≠false ()

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

cong : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

-- If two distinct 2-bit inputs get the same 1-bit message from Alice,
-- Bob cannot distinguish them on the diagonal!
collide :
  (msg : Bool → Bool → Bool) →
  (dec : Bool → Bool → Bool → Bool) →
  (∀ x1 x2 y1 y2 → dec (msg x1 x2) y1 y2 ≡ eq2 x1 x2 y1 y2) →
  (a1 a2 b1 b2 : Bool) →
  msg a1 a2 ≡ msg b1 b2 →
  eq2 a1 a2 a1 a2 ≡ true →
  eq2 b1 b2 a1 a2 ≡ false →
  ⊥
collide msg dec ok a1 a2 b1 b2 same t1 f2 =
  let step1 : true ≡ dec (msg a1 a2) a1 a2
      step1 = trans (sym t1) (sym (ok a1 a2 a1 a2))
      step2 : dec (msg a1 a2) a1 a2 ≡ dec (msg b1 b2) a1 a2
      step2 = cong (λ m → dec m a1 a2) same
      step3 : dec (msg b1 b2) a1 a2 ≡ false
      step3 = trans (ok b1 b2 a1 a2) f2
  in true≠false (trans step1 (trans step2 step3))

classical-1bit-eq2-impossible :
  (msg : Bool → Bool → Bool) →
  (dec : Bool → Bool → Bool → Bool) →
  (∀ x1 x2 y1 y2 → dec (msg x1 x2) y1 y2 ≡ eq2 x1 x2 y1 y2) →
  ⊥
classical-1bit-eq2-impossible msg dec ok
  with msg false false in m00 | msg false true in m01 | msg true false in m10
... | false | false | _     = collide msg dec ok false false false true  (trans m00 (sym m01)) refl refl
... | true  | true  | _     = collide msg dec ok false false false true  (trans m00 (sym m01)) refl refl
... | false | true  | false = collide msg dec ok false false true  false (trans m00 (sym m10)) refl refl
... | false | true  | true  = collide msg dec ok false true  true  false (trans m01 (sym m10)) refl refl
... | true  | false | true  = collide msg dec ok false false true  false (trans m00 (sym m10)) refl refl
... | true  | false | false = collide msg dec ok false true  true  false (trans m01 (sym m10)) refl refl

------------------------------------------------------------------------
-- 3. GHZ-Mermin 3-Party Parity Impossibility for Local Deterministic Tables
--    Encoding: false = +1, true = -1 (so multiplication becomes ⊕).
--    Quantum GHZ state (|000> + |111>)/sqrt(2) satisfies with probability 1:
--      XXX = +1 (false), XYY = -1 (true), YXY = -1 (true), YYX = -1 (true).
--    No local deterministic assignment (aX, aY, bX, bY, cX, cY) can satisfy all 4!
------------------------------------------------------------------------

-- Algebraic cancellation: XORing all 4 GHZ LHS terms cancels every local variable
-- twice and identically equals false for ALL 6 Booleans!
ghz-lhs-zero :
  ∀ (aX aY bX bY cX cY : Bool) →
  ((aX ⊕ bX ⊕ cX) ⊕ (aX ⊕ bY ⊕ cY)) ⊕ ((aY ⊕ bX ⊕ cY) ⊕ (aY ⊕ bY ⊕ cX)) ≡ false
ghz-lhs-zero false false false false false false = refl
ghz-lhs-zero false false false false false true  = refl
ghz-lhs-zero false false false false true  false = refl
ghz-lhs-zero false false false false true  true  = refl
ghz-lhs-zero false false false true  false false = refl
ghz-lhs-zero false false false true  false true  = refl
ghz-lhs-zero false false false true  true  false = refl
ghz-lhs-zero false false false true  true  true  = refl
ghz-lhs-zero false false true  false false false = refl
ghz-lhs-zero false false true  false false true  = refl
ghz-lhs-zero false false true  false true  false = refl
ghz-lhs-zero false false true  false true  true  = refl
ghz-lhs-zero false false true  true  false false = refl
ghz-lhs-zero false false true  true  false true  = refl
ghz-lhs-zero false false true  true  true  false = refl
ghz-lhs-zero false false true  true  true  true  = refl
ghz-lhs-zero false true  false false false false = refl
ghz-lhs-zero false true  false false false true  = refl
ghz-lhs-zero false true  false false true  false = refl
ghz-lhs-zero false true  false false true  true  = refl
ghz-lhs-zero false true  false true  false false = refl
ghz-lhs-zero false true  false true  false true  = refl
ghz-lhs-zero false true  false true  true  false = refl
ghz-lhs-zero false true  false true  true  true  = refl
ghz-lhs-zero false true  true  false false false = refl
ghz-lhs-zero false true  true  false false true  = refl
ghz-lhs-zero false true  true  false true  false = refl
ghz-lhs-zero false true  true  false true  true  = refl
ghz-lhs-zero false true  true  true  false false = refl
ghz-lhs-zero false true  true  true  false true  = refl
ghz-lhs-zero false true  true  true  true  false = refl
ghz-lhs-zero false true  true  true  true  true  = refl
ghz-lhs-zero true  false false false false false = refl
ghz-lhs-zero true  false false false false true  = refl
ghz-lhs-zero true  false false false true  false = refl
ghz-lhs-zero true  false false false true  true  = refl
ghz-lhs-zero true  false false true  false false = refl
ghz-lhs-zero true  false false true  false true  = refl
ghz-lhs-zero true  false false true  true  false = refl
ghz-lhs-zero true  false false true  true  true  = refl
ghz-lhs-zero true  false true  false false false = refl
ghz-lhs-zero true  false true  false false true  = refl
ghz-lhs-zero true  false true  false true  false = refl
ghz-lhs-zero true  false true  false true  true  = refl
ghz-lhs-zero true  false true  true  false false = refl
ghz-lhs-zero true  false true  true  false true  = refl
ghz-lhs-zero true  false true  true  true  false = refl
ghz-lhs-zero true  false true  true  true  true  = refl
ghz-lhs-zero true  true  false false false false = refl
ghz-lhs-zero true  true  false false false true  = refl
ghz-lhs-zero true  true  false false true  false = refl
ghz-lhs-zero true  true  false false true  true  = refl
ghz-lhs-zero true  true  false true  false false = refl
ghz-lhs-zero true  true  false true  false true  = refl
ghz-lhs-zero true  true  false true  true  false = refl
ghz-lhs-zero true  true  false true  true  true  = refl
ghz-lhs-zero true  true  true  false false false = refl
ghz-lhs-zero true  true  true  false false true  = refl
ghz-lhs-zero true  true  true  false true  false = refl
ghz-lhs-zero true  true  true  false true  true  = refl
ghz-lhs-zero true  true  true  true  false false = refl
ghz-lhs-zero true  true  true  true  false true  = refl
ghz-lhs-zero true  true  true  true  true  false = refl
ghz-lhs-zero true  true  true  true  true  true  = refl

cong2 : ∀ {A B C : Set} (f : A → B → C) {a1 a2 : A} {b1 b2 : B} →
        a1 ≡ a2 → b1 ≡ b2 → f a1 b1 ≡ f a2 b2
cong2 f refl refl = refl

ghz-no-local-table :
  ∀ (aX aY bX bY cX cY : Bool) →
  (aX ⊕ bX ⊕ cX ≡ false) →
  (aX ⊕ bY ⊕ cY ≡ true) →
  (aY ⊕ bX ⊕ cY ≡ true) →
  (aY ⊕ bY ⊕ cX ≡ true) →
  ⊥
ghz-no-local-table aX aY bX bY cX cY h1 h2 h3 h4 =
  let rhs : ((aX ⊕ bX ⊕ cX) ⊕ (aX ⊕ bY ⊕ cY)) ⊕ ((aY ⊕ bX ⊕ cY) ⊕ (aY ⊕ bY ⊕ cX)) ≡ true
      rhs = cong2 _⊕_ (cong2 _⊕_ h1 h2) (cong2 _⊕_ h3 h4)
  in true≠false (trans (sym rhs) (ghz-lhs-zero aX aY bX bY cX cY))
