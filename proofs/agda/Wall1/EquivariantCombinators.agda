{-# OPTIONS --safe --without-K #-}

-- Pilot B27 (Tick 3 — Gap Q1.1: Equivariant Capability Combinator Grammar vs. Untrusted Raw Primitives):
-- Directly builds on Codex A30 [030] ("isolation alone does not select equivariant primitives;
-- an isolated local reset fails frame naturality in 6,144/8,192 cases"):
--   1. Defines a minimal higher-order capability grammar `EquivTerm` closed under identity,
--      black-box callback invocation, sequential composition, and bounded iteration (`iterC n`).
--   2. Proves BY STRUCTURAL INDUCTION OVER ALL TERMS `e : EquivTerm` (zero runtime scanning!):
--        (a) Totality (definitional structural recursion),
--        (b) Pointwise extensionality (`equiv-extensional`: respects Law 1 presentation invariance),
--        (c) Universal frame naturality (`equiv-frame-natural`: conjFun π (evalTerm e f) s ≡ evalTerm e (conjFun π f) s
--            for EVERY term e, EVERY frame π ∈ B_2, EVERY total local function f : State -> State, and EVERY s!).
--   3. Proves TWO sharp negative controls:
--        (a) Adding ONLY the read-free, total, extensional local constant `constFalse` breaks frame naturality
--            (`constFalse-breaks-naturality` under compFrame), proving isolation/read-freedom alone is insufficient!
--        (b) Adding ONLY an ambient-frame read `readOrient` breaks hidden-frame independence immediately
--            (`readOrient-breaks-independence`).

module Wall1.EquivariantCombinators where

data Bool : Set where
  false : Bool
  true  : Bool

data ℕ : Set where
  zero : ℕ
  suc  : ℕ → ℕ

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

State : Set
State = Bool × Bool

Frame : Set
Frame = Bool × (Bool × Bool)   -- (swap, flip0, flip1)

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

conjFun : Frame → (State → State) → State → State
conjFun π f s = applyFrame π (f (invFrame π s))

-- =========================================================================
-- 1. EQUIVARIANT CAPABILITY COMBINATOR GRAMMAR (ZERO RUNTIME SCANS!)
-- =========================================================================

data EquivTerm : Set where
  idC   : EquivTerm
  callF : EquivTerm
  compC : EquivTerm → EquivTerm → EquivTerm
  iterC : ℕ → EquivTerm → EquivTerm

iterFn : ℕ → (State → State) → State → State
iterFn zero    g s = s
iterFn (suc n) g s = g (iterFn n g s)

-- Structurally total evaluator (terminates by construction on every EquivTerm)
evalTerm : EquivTerm → (State → State) → State → State
evalTerm idC           f s = s
evalTerm callF         f s = f s
evalTerm (compC e2 e1) f s = evalTerm e2 f (evalTerm e1 f s)
evalTerm (iterC n e)   f s = iterFn n (evalTerm e f) s

-- 2A. Structural Proof of Pointwise Extensionality (Law 1 Presentation Invariance)
iterFn-ext :
  ∀ n {g h : State → State} → (∀ x → g x ≡ h x) → ∀ s → iterFn n g s ≡ iterFn n h s
iterFn-ext zero            eq s = refl
iterFn-ext (suc n) {g} {h} eq s = trans (eq (iterFn n g s)) (cong h (iterFn-ext n eq s))

equiv-extensional :
  ∀ e {f g : State → State} → (∀ x → f x ≡ g x) → ∀ s → evalTerm e f s ≡ evalTerm e g s
equiv-extensional idC                   eq s = refl
equiv-extensional callF                 eq s = eq s
equiv-extensional (compC e2 e1) {f} {g} eq s =
  trans (equiv-extensional e2 eq (evalTerm e1 f s))
        (cong (evalTerm e2 g) (equiv-extensional e1 eq s))
equiv-extensional (iterC n e)           eq s =
  iterFn-ext n (equiv-extensional e eq) s

-- 2B. Structural Proof of Universal Frame Naturality (EVERY term e, EVERY frame π, EVERY f, EVERY s!)
iterFn-natural :
  ∀ n π (g h : State → State) →
  (∀ x → conjFun π g x ≡ h x) →
  ∀ s → conjFun π (iterFn n g) s ≡ iterFn n h s
iterFn-natural zero    π g h step s = frame-inv-left π s
iterFn-natural (suc n) π g h step s =
  trans (cong (applyFrame π) (cong g (sym (frame-inv-right π (iterFn n g (invFrame π s))))))
        (trans (step (conjFun π (iterFn n g) s))
               (cong h (iterFn-natural n π g h step s)))

equiv-frame-natural :
  ∀ e π f s → conjFun π (evalTerm e f) s ≡ evalTerm e (conjFun π f) s
equiv-frame-natural idC           π f s = frame-inv-left π s
equiv-frame-natural callF         π f s = refl
equiv-frame-natural (compC e2 e1) π f s =
  trans (cong (applyFrame π)
              (cong (evalTerm e2 f)
                    (sym (frame-inv-right π (evalTerm e1 f (invFrame π s))))))
        (trans (equiv-frame-natural e2 π f (conjFun π (evalTerm e1 f) s))
               (cong (evalTerm e2 (conjFun π f)) (equiv-frame-natural e1 π f s)))
equiv-frame-natural (iterC n e)   π f s =
  iterFn-natural n π (evalTerm e f) (evalTerm e (conjFun π f))
                 (equiv-frame-natural e π f) s

-- =========================================================================
-- 3. NEGATIVE CONTROLS: EXTENDING THE GRAMMAR BREAKS INVARIANTS IMMEDIATELY
-- =========================================================================

-- 3A. Negative Control 1 (Codex A30 catch!):
--     Adding an ISOLATED, READ-FREE, TOTAL, EXTENSIONAL constant reset `constFalse`
--     IMMEDIATELY breaks frame naturality!
constFalse : (State → State) → State → State
constFalse _ _ = (false , false)

-- It IS extensional (respects Law 1 callback equivalence)...
constFalse-extensional :
  ∀ {f g : State → State} → (∀ x → f x ≡ g x) → ∀ s → constFalse f s ≡ constFalse g s
constFalse-extensional _ _ = refl

-- ...YET it BREAKS frame naturality under compFrame!
state-11-neq-00 : ¬ (_≡_ {State} (true , true) (false , false))
state-11-neq-00 ()

constFalse-breaks-naturality :
  ¬ (∀ π f s → conjFun π (constFalse f) s ≡ constFalse (conjFun π f) s)
constFalse-breaks-naturality nat =
  state-11-neq-00 (nat compFrame (λ x → x) (false , false))

-- 3B. Negative Control 2:
--     Adding an ambient-frame read primitive `readOrient` breaks hidden-frame independence!
readOrient : Frame → State → State
readOrient (_ , (f0 , _)) (x0 , x1) = (xor f0 x0 , x1)

state-00-neq-10 : ¬ (_≡_ {State} (false , false) (true , false))
state-00-neq-10 ()

readOrient-breaks-independence :
  ¬ (readOrient idFrame (false , false) ≡ readOrient compFrame (false , false))
readOrient-breaks-independence ()
