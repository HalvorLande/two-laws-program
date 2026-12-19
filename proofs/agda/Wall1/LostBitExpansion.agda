{-# OPTIONS --safe --without-K #-}

-- Pilot B26 (Tick 2 — The Lost-Bit Expansion Theorem & Isolation-Boundary Naturality):
-- Directly answers Codex [029] §4 and advances the Lock-and-Key Unification (Q2 <-> Q1):
--   Part A (Lost-Bit Expansion at K=2):
--     1. Proves global bitwise complement commutes with ALL 8 signed wire permutations B_2,
--        so the 2-bit quotient SignedClass (forgetting the global complement bit) is 100%
--        lossless for every signed wire permutation.
--     2. Introduces ONE reversible transposition tau01 swapping (false,false) <-> (false,true).
--     3. Proves NO offline receiver holding only SignedClass (0 extra bits, 0 late callbacks)
--        can compute conjFun π tau01 s for all π, s.
--     4. Proves BOTH (i) retaining 1 extra bit (SignedClass × Bool, 0 callbacks) AND
--        (ii) keeping SignedClass + 1-bit late callback succeed identically for all π, s.
--   Part B (Isolation / Parametricity Boundary):
--     5. Proves an isolated black-box higher-order client isoClient(f)(s) = f(f(s)) obeys
--        exact frame naturality across ALL frames π and ALL functions f : State -> State.
--     6. Constructs two distinct raw words (emptyWord vs doubleSwapWord) that evaluate to the
--        EXACT SAME state function (pointwise equal), and proves a raw-syntax-peeking client
--        violates extensional presentation invariance (Law 1), whereas every isolated client
--        respects it automatically!

module Wall1.LostBitExpansion where

data Bool : Set where
  false : Bool
  true  : Bool

data ⊥ : Set where

¬_ : Set → Set
¬ A = A → ⊥

data _≡_ {A : Set} (x : A) : A → Set where
  refl : x ≡ x

{-# BUILTIN EQUALITY _≡_ #-}

cong : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

record _×_ (A B : Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B

open _×_ public

record Σ (A : Set) (B : A → Set) : Set where
  constructor _,s_
  field
    fst : A
    snd : B fst

not : Bool → Bool
not false = true
not true  = false

xor : Bool → Bool → Bool
xor false b = b
xor true  b = not b

xor-involutive : ∀ a b → xor a (xor a b) ≡ b
xor-involutive false b     = refl
xor-involutive true  false = refl
xor-involutive true  true  = refl

xor-not-r : ∀ a b → xor a (not b) ≡ not (xor a b)
xor-not-r false b     = refl
xor-not-r true  false = refl
xor-not-r true  true  = refl

not-involutive : ∀ b → not (not b) ≡ b
not-involutive false = refl
not-involutive true  = refl

-- 2-bit sensor state and 8-element hyperoctahedral group B_2 = Z_2^2 ⋊ S_2
State : Set
State = Bool × Bool

Frame : Set
Frame = Bool × (Bool × Bool)   -- (swap, flip0, flip1)

Rule : Set
Rule = Bool × (Bool × Bool)

idFrame : Frame
idFrame = false , (false , false)

compFrame : Frame
compFrame = false , (true , true)

applyFrame : Frame → State → State
applyFrame (false , (f0 , f1)) (x0 , x1) = (xor f0 x0 , xor f1 x1)
applyFrame (true  , (f0 , f1)) (x0 , x1) = (xor f0 x1 , xor f1 x0)

invFrame : Frame → State → State
invFrame (false , (f0 , f1)) (z0 , z1) = (xor f0 z0 , xor f1 z1)
invFrame (true  , (f0 , f1)) (z0 , z1) = (xor f1 z1 , xor f0 z0)

applyRule : Rule → State → State
applyRule = applyFrame

frame-inv-left : ∀ π s → applyFrame π (invFrame π s) ≡ s
frame-inv-left (false , (f0 , f1)) (z0 , z1)
  with xor-involutive f0 z0 | xor-involutive f1 z1
... | p0 | p1 rewrite p0 | p1 = refl
frame-inv-left (true  , (f0 , f1)) (z0 , z1)
  with xor-involutive f0 z0 | xor-involutive f1 z1
... | p0 | p1 rewrite p0 | p1 = refl

frame-inv-right : ∀ π s → invFrame π (applyFrame π s) ≡ s
frame-inv-right (false , (f0 , f1)) (x0 , x1)
  with xor-involutive f0 x0 | xor-involutive f1 x1
... | p0 | p1 rewrite p0 | p1 = refl
frame-inv-right (true  , (f0 , f1)) (x0 , x1)
  with xor-involutive f0 x1 | xor-involutive f1 x0
... | p0 | p1 rewrite p0 | p1 = refl

-- General frame conjugation for ANY local function f : State -> State
conjFun : Frame → (State → State) → State → State
conjFun π f s = applyFrame π (f (invFrame π s))

-- =========================================================================
-- PART A: THE LOST-BIT EXPANSION THEOREM (CODEX [029] §4)
-- =========================================================================

-- 1. Global complement commutes with EVERY signed wire permutation r ∈ B_2!
complement-commutes-with-all-signed :
  ∀ r s → conjFun compFrame (applyRule r) s ≡ applyRule r s
complement-commutes-with-all-signed (false , (m0 , m1)) (x0 , x1)
  with xor-not-r m0 x0 | xor-not-r m1 x1
... | p0 | p1 rewrite p0 | p1 | not-involutive (xor m0 x0) | not-involutive (xor m1 x1) = refl
complement-commutes-with-all-signed (true  , (m0 , m1)) (x0 , x1)
  with xor-not-r m0 x1 | xor-not-r m1 x0
... | p0 | p1 rewrite p0 | p1 | not-involutive (xor m0 x1) | not-involutive (xor m1 x0) = refl

-- 2-bit canonical signed-operation frame quotient (forgetting the global complement bit f0!)
SignedClass : Set
SignedClass = Bool × Bool   -- (swap, xor f0 f1)

projectSigned : Frame → SignedClass
projectSigned (sw , (f0 , f1)) = (sw , xor f0 f1)

-- Canonical representative of a SignedClass (sets flip0 = false)
canonRep : SignedClass → Frame
canonRep (sw , d) = (sw , (false , d))

-- Exact proof that SignedClass is 100% lossless for ALL signed rules r ∈ B_2!
signed-class-exact-for-signed-rules :
  ∀ π r s → conjFun (canonRep (projectSigned π)) (applyRule r) s ≡ conjFun π (applyRule r) s
signed-class-exact-for-signed-rules (false , (false , f1)) (false , (m0 , m1)) (x0 , x1) = refl
signed-class-exact-for-signed-rules (false , (false , f1)) (true  , (m0 , m1)) (x0 , x1) = refl
signed-class-exact-for-signed-rules (false , (true  , false)) (false , (m0 , m1)) (x0 , x1)
  with xor-not-r m0 x0 | xor-not-r m1 x1
... | p0 | p1 rewrite p0 | p1 | not-involutive (xor m0 x0) | not-involutive (xor m1 x1) = refl
signed-class-exact-for-signed-rules (false , (true  , false)) (true  , (m0 , m1)) (x0 , x1)
  with xor-not-r m0 x1 | xor-not-r m1 x0
... | p0 | p1 rewrite p0 | p1 = refl
signed-class-exact-for-signed-rules (false , (true  , true)) (false , (m0 , m1)) (x0 , x1)
  with xor-not-r m0 x0 | xor-not-r m1 x1
... | p0 | p1 rewrite p0 | p1 | not-involutive (xor m0 x0) | not-involutive (xor m1 x1) = refl
signed-class-exact-for-signed-rules (false , (true  , true)) (true  , (m0 , m1)) (x0 , x1)
  with xor-not-r m0 x1 | xor-not-r m1 x0
... | p0 | p1 rewrite p0 | p1 | not-involutive (xor m0 x1) | not-involutive (xor m1 x0) = refl
signed-class-exact-for-signed-rules (true  , (false , f1)) (false , (m0 , m1)) (x0 , x1) = refl
signed-class-exact-for-signed-rules (true  , (false , f1)) (true  , (m0 , m1)) (x0 , x1) = refl
signed-class-exact-for-signed-rules (true  , (true  , false)) (false , (m0 , m1)) (x0 , x1)
  with xor-not-r m0 x1 | xor-not-r m1 x0
... | p0 | p1 rewrite p0 | p1 | not-involutive (xor m0 x1) | not-involutive (xor m1 x0) = refl
signed-class-exact-for-signed-rules (true  , (true  , false)) (true  , (m0 , m1)) (x0 , x1)
  with xor-not-r m0 x0 | xor-not-r m1 x1
... | p0 | p1 rewrite p0 | p1 = refl
signed-class-exact-for-signed-rules (true  , (true  , true)) (false , (m0 , m1)) (x0 , x1)
  with xor-not-r m0 x1 | xor-not-r m1 x0
... | p0 | p1 rewrite p0 | p1 | not-involutive (xor m0 x1) | not-involutive (xor m1 x0) = refl
signed-class-exact-for-signed-rules (true  , (true  , true)) (true  , (m0 , m1)) (x0 , x1)
  with xor-not-r m0 x0 | xor-not-r m1 x1
... | p0 | p1 rewrite p0 | p1 | not-involutive (xor m0 x0) | not-involutive (xor m1 x1) = refl

-- 2. The newly admitted reversible transposition tau01: swaps (false,false) <-> (false,true)
tau01 : State → State
tau01 (false , false) = (false , true)
tau01 (false , true)  = (false , false)
tau01 (true  , x1)    = (true  , x1)

tau01-involutive : ∀ s → tau01 (tau01 s) ≡ s
tau01-involutive (false , false) = refl
tau01-involutive (false , true)  = refl
tau01-involutive (true  , false) = refl
tau01-involutive (true  , true)  = refl

-- 3. IMPOSSIBILITY FOR OFFLINE 2-BIT RECEIVER (no retained bit, no late callback):
state-01-neq-00 : ¬ (_≡_ {State} (false , true) (false , false))
state-01-neq-00 ()

offline-signed-class-fails-transposition :
  ¬ (Σ (SignedClass → State → State)
       (λ R → ∀ π s → R (projectSigned π) s ≡ conjFun π tau01 s))
offline-signed-class-fails-transposition (R ,s ok) =
  state-01-neq-00 (trans (sym p1) p2)
  where
    -- Notice projectSigned idFrame = (false, false) = projectSigned compFrame!
    p1 : R (false , false) (false , false) ≡ (false , true)
    p1 = ok idFrame (false , false)

    p2 : R (false , false) (false , false) ≡ (false , false)
    p2 = ok compFrame (false , false)

-- 4. POSITIVE WITNESSES: (i) 1 extra retained bit (0 callbacks) AND (ii) 1-bit late callback
reconstructFrame : SignedClass → Bool → Frame
reconstructFrame (sw , d) f0 = (sw , (f0 , xor f0 d))

reconstruct-exact : ∀ π → reconstructFrame (projectSigned π) (fst (snd π)) ≡ π
reconstruct-exact (sw , (false , false)) = refl
reconstruct-exact (sw , (false , true))  = refl
reconstruct-exact (sw , (true  , false)) = refl
reconstruct-exact (sw , (true  , true))  = refl

-- (i) Receiver with 1 extra retained bit (3 bits upfront, 0 late callbacks)
retainEncode : Frame → SignedClass × Bool
retainEncode π = (projectSigned π , fst (snd π))

retainEval : (SignedClass × Bool) → (State → State) → State → State
retainEval (cls , b) f s = conjFun (reconstructFrame cls b) f s

one-extra-bit-succeeds :
  ∀ π f s → retainEval (retainEncode π) f s ≡ conjFun π f s
one-extra-bit-succeeds π f s rewrite reconstruct-exact π = refl

-- (ii) Receiver with 2 offline bits + 1-bit late callback asking for orientBit(π)
lateCallbackEval : SignedClass → Bool → (State → State) → State → State
lateCallbackEval cls lateBit f s = conjFun (reconstructFrame cls lateBit) f s

one-bit-late-callback-succeeds :
  ∀ π f s → lateCallbackEval (projectSigned π) (fst (snd π)) f s ≡ conjFun π f s
one-bit-late-callback-succeeds π f s rewrite reconstruct-exact π = refl

-- =========================================================================
-- PART B: ISOLATION / PARAMETRICITY BOUNDARY (THE LOCK-AND-KEY BRIDGE!)
-- =========================================================================

-- 5. An isolated black-box higher-order client interacts with f ONLY by calling f.
isoClient : (State → State) → State → State
isoClient f s = f (f s)

isolated-client-frame-natural :
  ∀ π f s → conjFun π (isoClient f) s ≡ isoClient (conjFun π f) s
isolated-client-frame-natural π f s
  rewrite frame-inv-right π (f (invFrame π s)) = refl

-- 6. Raw syntax peeking violates Law 1 presentation invariance!
--    Consider a minimal raw instruction stream (list of tau01 instructions).
data Word : Set where
  emptyW : Word
  consT  : Word → Word

evalWord : Word → State → State
evalWord emptyW    s = s
evalWord (consT w) s = tau01 (evalWord w s)

wordEmpty : Word
wordEmpty = emptyW

wordDoubleTau : Word
wordDoubleTau = consT (consT emptyW)

-- The two raw words are EXTENSIONALLY IDENTICAL (both compute the identity function on State!)
words-extensionally-equal : ∀ s → evalWord wordEmpty s ≡ evalWord wordDoubleTau s
words-extensionally-equal s = sym (tau01-involutive s)

-- Any isolated black-box client automatically respects pointwise extensional equality (Law 1!)
iso-respects-ext :
  ∀ {f g : State → State} → (∀ x → f x ≡ g x) → ∀ s → isoClient f s ≡ isoClient g s
iso-respects-ext {f} {g} eq s = trans (eq (f s)) (cong g (eq s))

iso-respects-extensional-equality :
  ∀ s → isoClient (evalWord wordEmpty) s ≡ isoClient (evalWord wordDoubleTau) s
iso-respects-extensional-equality = iso-respects-ext words-extensionally-equal

-- A non-isolated client that peeks at raw word syntax (e.g., whether the word is empty)
-- BREAKS extensional presentation invariance (returns false on wordEmpty, true on wordDoubleTau)!
peekingClient : Word → Bool
peekingClient emptyW    = false
peekingClient (consT _) = true

bool-neq : ¬ (_≡_ {Bool} false true)
bool-neq ()

syntax-peeking-breaks-invariance :
  ¬ (peekingClient wordEmpty ≡ peekingClient wordDoubleTau)
syntax-peeking-breaks-invariance ()
