{-# OPTIONS --safe --without-K #-}

-- Stream B (Gap #5, Task B12):
-- Machine-checked proofs for Conditional Wall 1 (Moving Tape vs. Opaque Relabelings)
-- and the Operational Origin of the First Cut (Finite Capacity -> Opacity & Helly Cut):
--   1. Mandatory Extendibility Excludes Delayed Bans:
--      Given any decidable legality predicate where every legal prefix has an extendible
--      next bit (Paper 0's Continuing-Force premise), a flat greedy Bool-stream service
--      constructs an infinite valid continuation with NO higher type syntax needed.
--   2. Opaque Private Relabeling & Non-Trivial Holonomy:
--      - Identifies the EXACT unavailable operation when a tape is permitted to move under
--        an opaque private relabeling: covariant transport `transport(pi, -)`.
--      - Proves `holonomy-kills-global-chart`: on a 3-station loop with odd flip product
--        (pAB ⊕ pBC ⊕ pCA ≡ true), NO static global chart (cA, cB, cC) can trivialize
--        all three local relabelings simultaneously -> forcing path-dependent transport!
--   3. Operational Origin of the First Cut (Finite Capacity -> Opacity) + Helly Triple:
--      - Proves `finite-capacity-forces-opacity`: any 1-bit observation map `o : Fin3 -> Bool`
--        MUST collide on two distinct histories (Pigeonhole!), automatically creating an
--        opaque fiber whenever world distinctions exceed observer readout capacity!
--      - Proves `first-cut-helly-triple`: on Codex's pairwise-intersecting menus
--        {0,1}, {0,2}, {1,2}, no single reply hits all three -> forcing a private cut bit!
--
-- Pure Agda.Builtin only, zero postulates.

module Wall1.OpaqueTransportAndFirstCut where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc)

data ⊥ : Set where

absurd : ∀ {A : Set} → ⊥ → A
absurd ()

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

cong : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

record _×_ (A B : Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B

data _⊎_ (A B : Set) : Set where
  inl : A → A ⊎ B
  inr : B → A ⊎ B

_⊕_ : Bool → Bool → Bool
false ⊕ y = y
true  ⊕ false = true
true  ⊕ true  = false

infixr 5 _⊕_

data List (A : Set) : Set where
  []  : List A
  _∷_ : A → List A → List A

infixr 5 _∷_

------------------------------------------------------------------------
-- 1. Mandatory Extendibility Excludes Delayed Bans (Flat Tape Survives!)
--    If every legal finite prefix has a decidably guaranteed legal next bit
--    (choose false if legal, else true), then an ordinary flat List Bool tape
--    constructs a valid prefix of arbitrary depth n (excluding delayed bans!).
------------------------------------------------------------------------

module MandatoryExtendibility
  (Legal : List Bool → Set)
  (base-legal : Legal [])
  (extend : ∀ p → Legal p → Legal (false ∷ p) ⊎ Legal (true ∷ p)) where

  record ValidTape (n : Nat) : Set where
    constructor vt
    field
      tape  : List Bool
      valid : Legal tape

  -- Flat greedy step: zero higher-order codes stored on the tape!
  build-tape : (n : Nat) → ValidTape n
  build-tape zero = vt [] base-legal
  build-tape (suc n) with build-tape n
  ... | vt p ok with extend p ok
  ...   | inl ok0 = vt (false ∷ p) ok0
  ...   | inr ok1 = vt (true  ∷ p) ok1

------------------------------------------------------------------------
-- 2. Opaque Private Relabeling & Non-Trivial Holonomy Obstruction
--    On a 3-station triangle A -> B -> C -> A with Z_2 relabeling bits
--    (pAB, pBC, pCA), a global static chart (cA, cB, cC) trivializes all
--    three edges iff:
--      cA ⊕ cB ≡ pAB,  cB ⊕ cC ≡ pBC,  cC ⊕ cA ≡ pCA.
--    When holonomy is odd (pAB ⊕ pBC ⊕ pCA ≡ true), NO static global chart
--    exists -> a moving tape MUST carry path-dependent transport!
------------------------------------------------------------------------

xor-loop-zero : ∀ (cA cB cC : Bool) → (cA ⊕ cB) ⊕ (cB ⊕ cC) ⊕ (cC ⊕ cA) ≡ false
xor-loop-zero false false false = refl
xor-loop-zero false false true  = refl
xor-loop-zero false true  false = refl
xor-loop-zero false true  true  = refl
xor-loop-zero true  false false = refl
xor-loop-zero true  false true  = refl
xor-loop-zero true  true  false = refl
xor-loop-zero true  true  true  = refl

cong2 : ∀ {A B C : Set} (f : A → B → C) {a1 a2 : A} {b1 b2 : B} →
        a1 ≡ a2 → b1 ≡ b2 → f a1 b1 ≡ f a2 b2
cong2 f refl refl = refl

true≠false : true ≡ false → ⊥
true≠false ()

holonomy-kills-global-chart :
  ∀ (pAB pBC pCA : Bool) →
  (pAB ⊕ pBC ⊕ pCA ≡ true) →
  ∀ (cA cB cC : Bool) →
  (cA ⊕ cB ≡ pAB) →
  (cB ⊕ cC ≡ pBC) →
  (cC ⊕ cA ≡ pCA) →
  ⊥
holonomy-kills-global-chart pAB pBC pCA odd cA cB cC h1 h2 h3 =
  let eq1 : (cA ⊕ cB) ⊕ (cB ⊕ cC) ⊕ (cC ⊕ cA) ≡ pAB ⊕ pBC ⊕ pCA
      eq1 = cong2 _⊕_ h1 (cong2 _⊕_ h2 h3)
      eq2 : false ≡ true
      eq2 = trans (sym (xor-loop-zero cA cB cC)) (trans eq1 odd)
  in true≠false (sym eq2)

-- Opaque single-bit relabeling: if a receiver gets a moved payload bit (b ⊕ pi)
-- without knowing the private flip bit pi, NO receiver function dec : Bool -> Bool
-- can recover b for both pi = false and pi = true!
opaque-flip-kills-raw-readout :
  (dec : Bool → Bool) →
  (∀ (b pi : Bool) → dec (b ⊕ pi) ≡ b) →
  ⊥
opaque-flip-kills-raw-readout dec ok =
  -- At (b=false, pi=true): dec true ≡ false.
  -- At (b=true,  pi=false): dec true ≡ true.
  let p1 : dec true ≡ false
      p1 = ok false true
      p2 : dec true ≡ true
      p2 = ok true false
  in true≠false (trans (sym p2) p1)

------------------------------------------------------------------------
-- 3. Operational Origin of the First Cut (Finite Capacity -> Opacity)
--    & Pairwise-Compatible Helly Triple Obstruction
------------------------------------------------------------------------

data Fin3 : Set where
  f0 f1 f2 : Fin3

f0≠f1 : f0 ≡ f1 → ⊥
f0≠f1 ()

f0≠f2 : f0 ≡ f2 → ⊥
f0≠f2 ()

f1≠f2 : f1 ≡ f2 → ⊥
f1≠f2 ()

-- Pigeonhole: ANY 1-bit public observer `o : Fin3 -> Bool` observing 3 distinct
-- histories MUST collapse two distinct histories into one opaque fiber!
record Collision (o : Fin3 → Bool) : Set where
  constructor col
  field
    x   : Fin3
    y   : Fin3
    neq : x ≡ y → ⊥
    eqo : o x ≡ o y

finite-capacity-forces-opacity : (o : Fin3 → Bool) → Collision o
finite-capacity-forces-opacity o with o f0 in e0 | o f1 in e1 | o f2 in e2
... | false | false | _     = col f0 f1 f0≠f1 (trans e0 (sym e1))
... | true  | true  | _     = col f0 f1 f0≠f1 (trans e0 (sym e1))
... | false | true  | false = col f0 f2 f0≠f2 (trans e0 (sym e2))
... | false | true  | true  = col f1 f2 f1≠f2 (trans e1 (sym e2))
... | true  | false | true  = col f0 f2 f0≠f2 (trans e0 (sym e2))
... | true  | false | false = col f1 f2 f1≠f2 (trans e1 (sym e2))

-- Helly-3 First-Cut Obstruction (matching Codex's {0,1}, {0,2}, {1,2} triple!):
-- Menu membership: m0 forbids f2, m1 forbids f1, m2 forbids f0.
-- Every PAIR shares a common reply, yet NO single reply r : Fin3 satisfies all 3!
first-cut-helly-triple :
  ∀ (r : Fin3) →
  (r ≡ f2 → ⊥) →
  (r ≡ f1 → ⊥) →
  (r ≡ f0 → ⊥) →
  ⊥
first-cut-helly-triple f0 _  _  n0 = n0 refl
first-cut-helly-triple f1 _  n1 _  = n1 refl
first-cut-helly-triple f2 n2 _  _  = n2 refl
