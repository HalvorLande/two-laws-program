{-# OPTIONS --safe --without-K #-}

-- Pilot B29 (Tick 5 — Unified End-to-End Lock-and-Key Model: Q2 <-> Q1):
-- Integrates ALL SIX core theorems of the 4-Hour Q1+Q2 Research Program inside ONE single
-- self-contained operational system (State = Bool × Bool, Frame = B_2, SignedClass = B_2 / C,
-- EquivTerm capability grammar, tauAnti symmetric control, tau01 symmetry-breaking escape):
--   1. Q2 Opacity Exactness: 2-bit SignedClass serves ALL signed blind compositions AND ALL
--      higher-order EquivTerm combinators over signed rules with 100% fidelity (`lk-opaque-signed-naturality`).
--   2. Q2 -> Q1 Shield: Every EquivTerm combinator is structurally total, pointwise extensional
--      (`lk-equiv-extensional`), and universally frame-natural (`lk-equiv-frame-natural`).
--   3. Q2 Orbit-Block Cage: Every finite word over B_2 U {tauAnti} commutes with complement and
--      cannot reach tau01 (`lk-tau01-unreachable-from-sym`).
--   4. Q2 Expansion Breaks Opacity: Admitting tau01 breaks the 2-bit offline cut (`lk-offline-2bit-fails-tau01`),
--      while retaining +1 bit (or 1-bit late callback) restores universal exactness (`lk-3bit-restores-exactness`).
--   5. Q1 No-Callback Obstruction: No single-input extensional value decoder succeeds (`lk-extensional-single-input-fails`).
--   6. Three Integrated Negative Controls:
--        - Drop Equivariance (`constFalse`): breaks naturality (`lk-neg-constFalse-breaks-naturality`);
--        - Drop Isolation (`peekWord`): breaks Law 1 extensionality (`lk-neg-peekWord-breaks-extensionality`);
--        - Drop Asymmetric Demand (`tauAnti` instead of `tau01`): 2-bit opacity SURVIVES (`lk-antipodal-stays-exact-on-2bit`)!

module Wall1.LockAndKeyUnification where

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

not-involutive : ∀ b → not (not b) ≡ b
not-involutive false = refl
not-involutive true  = refl

xor-involutive : ∀ a b → xor a (xor a b) ≡ b
xor-involutive false b     = refl
xor-involutive true  false = refl
xor-involutive true  true  = refl

xor-not-r : ∀ a b → xor a (not b) ≡ not (xor a b)
xor-not-r false b     = refl
xor-not-r true  false = refl
xor-not-r true  true  = refl

-- =========================================================================
-- UNIFIED ARENA: 2-BIT STATE, HYPEROCTAHEDRAL FRAME GROUP B_2, 2-BIT QUOTIENT
-- =========================================================================

State : Set
State = Bool × Bool

Frame : Set
Frame = Bool × (Bool × Bool)   -- (swap, flip0, flip1)

Rule : Set
Rule = Bool × (Bool × Bool)

SignedClass : Set
SignedClass = Bool × Bool      -- (swap, xor flip0 flip1) = B_2 / {id, comp}

idFrame : Frame
idFrame = false , (false , false)

compFrame : Frame
compFrame = false , (true , true)

idRule : Rule
idRule = false , (false , false)

swapRule : Rule
swapRule = true , (false , false)

applyFrame : Frame → State → State
applyFrame (false , (f0 , f1)) (x0 , x1) = (xor f0 x0 , xor f1 x1)
applyFrame (true  , (f0 , f1)) (x0 , x1) = (xor f0 x1 , xor f1 x0)

invFrame : Frame → State → State
invFrame (false , (f0 , f1)) (z0 , z1) = (xor f0 z0 , xor f1 z1)
invFrame (true  , (f0 , f1)) (z0 , z1) = (xor f1 z1 , xor f0 z0)

applyRule : Rule → State → State
applyRule = applyFrame

comp : State → State
comp (x0 , x1) = (not x0 , not x1)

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

projectSigned : Frame → SignedClass
projectSigned (sw , (f0 , f1)) = (sw , xor f0 f1)

canonRep : SignedClass → Frame
canonRep (sw , d) = (sw , (false , d))

reconstructFrame : SignedClass → Bool → Frame
reconstructFrame (sw , d) f0 = (sw , (f0 , xor f0 d))

reconstruct-exact : ∀ π → reconstructFrame (projectSigned π) (fst (snd π)) ≡ π
reconstruct-exact (sw , (false , false)) = refl
reconstruct-exact (sw , (false , true))  = refl
reconstruct-exact (sw , (true  , false)) = refl
reconstruct-exact (sw , (true  , true))  = refl

-- Key helper: any frame π differs from canonRep (projectSigned π) by at most comp!
applyFrame-comp-l : ∀ π s → applyFrame π (comp s) ≡ comp (applyFrame π s)
applyFrame-comp-l (false , (f0 , f1)) (x0 , x1)
  rewrite xor-not-r f0 x0 | xor-not-r f1 x1 = refl
applyFrame-comp-l (true  , (f0 , f1)) (x0 , x1)
  rewrite xor-not-r f0 x1 | xor-not-r f1 x0 = refl

comp-involutive : ∀ s → comp (comp s) ≡ s
comp-involutive (x0 , x1) rewrite not-involutive x0 | not-involutive x1 = refl

-- General Centralizer Quotient Lemma:
-- Whenever a local operation f commutes with comp, its conjugation under ANY frame π
-- equals its conjugation under the 2-bit opaque quotient canonRep (projectSigned π)!
CommutesComp : (State → State) → Set
CommutesComp f = ∀ s → comp (f s) ≡ f (comp s)

-- Clean factorization: any frame with flip0 = true equals comp ∘ canonRep(projectSigned π)!
applyFrame-true-is-comp :
  ∀ sw f1 u → applyFrame (sw , (true , f1)) u ≡ comp (applyFrame (sw , (false , not f1)) u)
applyFrame-true-is-comp false false (x0 , x1) rewrite not-involutive x1 = refl
applyFrame-true-is-comp false true  (x0 , x1) = refl
applyFrame-true-is-comp true  false (x0 , x1) rewrite not-involutive x0 = refl
applyFrame-true-is-comp true  true  (x0 , x1) = refl

invFrame-true-is-comp :
  ∀ sw f1 s → invFrame (sw , (true , f1)) s ≡ comp (invFrame (sw , (false , not f1)) s)
invFrame-true-is-comp false false (z0 , z1) rewrite not-involutive z1 = refl
invFrame-true-is-comp false true  (z0 , z1) = refl
invFrame-true-is-comp true  false (z0 , z1) rewrite not-involutive z1 = refl
invFrame-true-is-comp true  true  (z0 , z1) = refl

-- Direct, clean lemma: for ANY f commuting with comp, 2-bit opaque quotient is 100% exact!
opaque-quotient-exact-for-any-commuting :
  ∀ π (f : State → State) → CommutesComp f →
  ∀ s → conjFun (canonRep (projectSigned π)) f s ≡ conjFun π f s
opaque-quotient-exact-for-any-commuting (sw , (false , f1)) f com s = refl
opaque-quotient-exact-for-any-commuting (sw , (true  , f1)) f com s =
  sym (trans (applyFrame-true-is-comp sw f1 (f (invFrame (sw , (true , f1)) s)))
             (trans (cong comp (cong (applyFrame q) (cong f (invFrame-true-is-comp sw f1 s))))
                    (trans (cong comp (cong (applyFrame q) (sym (com (invFrame q s)))))
                           (trans (cong comp (applyFrame-comp-l q (f (invFrame q s))))
                                  (comp-involutive (applyFrame q (f (invFrame q s))))))))
  where
    q : Frame
    q = sw , (false , not f1)

-- =========================================================================
-- 1. Q2 OPACITY & EQUIVARIANT HIGHER-ORDER COMBINATORS COMMUTE AS ONE DIAGRAM
-- =========================================================================

signed-commutes-comp : ∀ r → CommutesComp (applyRule r)
signed-commutes-comp r s = sym (applyFrame-comp-l r s)

-- Theorem 1A: Blind two-sender signed composition across TWO independent opaque 2-bit cuts!
lk-blind-signed-composition-lossless :
  ∀ πA πB fA fB s →
  conjFun (canonRep (projectSigned πB)) (applyRule fB)
          (conjFun (canonRep (projectSigned πA)) (applyRule fA) s)
  ≡ conjFun πB (applyRule fB) (conjFun πA (applyRule fA) s)
lk-blind-signed-composition-lossless πA πB fA fB s =
  trans (cong (conjFun (canonRep (projectSigned πB)) (applyRule fB))
              (opaque-quotient-exact-for-any-commuting πA (applyRule fA) (signed-commutes-comp fA) s))
        (opaque-quotient-exact-for-any-commuting πB (applyRule fB) (signed-commutes-comp fB)
                                                 (conjFun πA (applyRule fA) s))

-- Higher-Order Equivariant Capability Grammar
data EquivTerm : Set where
  idC   : EquivTerm
  callF : EquivTerm
  compC : EquivTerm → EquivTerm → EquivTerm
  iterC : ℕ → EquivTerm → EquivTerm

iterFn : ℕ → (State → State) → State → State
iterFn zero    g s = s
iterFn (suc n) g s = g (iterFn n g s)

evalTerm : EquivTerm → (State → State) → State → State
evalTerm idC           f s = s
evalTerm callF         f s = f s
evalTerm (compC e2 e1) f s = evalTerm e2 f (evalTerm e1 f s)
evalTerm (iterC n e)   f s = iterFn n (evalTerm e f) s

iterFn-ext :
  ∀ n {g h : State → State} → (∀ x → g x ≡ h x) → ∀ s → iterFn n g s ≡ iterFn n h s
iterFn-ext zero            eq s = refl
iterFn-ext (suc n) {g} {h} eq s = trans (eq (iterFn n g s)) (cong h (iterFn-ext n eq s))

-- Theorem 2A: Pointwise Extensionality (Law 1 Presentation Invariance)
lk-equiv-extensional :
  ∀ e {f g : State → State} → (∀ x → f x ≡ g x) → ∀ s → evalTerm e f s ≡ evalTerm e g s
lk-equiv-extensional idC                   eq s = refl
lk-equiv-extensional callF                 eq s = eq s
lk-equiv-extensional (compC e2 e1) {f} {g} eq s =
  trans (lk-equiv-extensional e2 eq (evalTerm e1 f s))
        (cong (evalTerm e2 g) (lk-equiv-extensional e1 eq s))
lk-equiv-extensional (iterC n e)           eq s =
  iterFn-ext n (lk-equiv-extensional e eq) s

iterFn-natural :
  ∀ n π (g h : State → State) →
  (∀ x → conjFun π g x ≡ h x) →
  ∀ s → conjFun π (iterFn n g) s ≡ iterFn n h s
iterFn-natural zero    π g h step s = frame-inv-left π s
iterFn-natural (suc n) π g h step s =
  trans (cong (applyFrame π) (cong g (sym (frame-inv-right π (iterFn n g (invFrame π s))))))
        (trans (step (conjFun π (iterFn n g) s))
               (cong h (iterFn-natural n π g h step s)))

-- Theorem 2B: Universal Frame Naturality
lk-equiv-frame-natural :
  ∀ e π f s → conjFun π (evalTerm e f) s ≡ evalTerm e (conjFun π f) s
lk-equiv-frame-natural idC           π f s = frame-inv-left π s
lk-equiv-frame-natural callF         π f s = refl
lk-equiv-frame-natural (compC e2 e1) π f s =
  trans (cong (applyFrame π)
              (cong (evalTerm e2 f)
                    (sym (frame-inv-right π (evalTerm e1 f (invFrame π s))))))
        (trans (lk-equiv-frame-natural e2 π f (conjFun π (evalTerm e1 f) s))
               (cong (evalTerm e2 (conjFun π f)) (lk-equiv-frame-natural e1 π f s)))
lk-equiv-frame-natural (iterC n e)   π f s =
  iterFn-natural n π (evalTerm e f) (evalTerm e (conjFun π f))
                 (lk-equiv-frame-natural e π f) s

-- Theorem 1B (THE UNIFIED LOCK-AND-KEY COMMUTATIVE DIAGRAM!):
-- Executing ANY EquivTerm combinator across the 2-bit opaque SignedClass cut matches
-- the full-frame transported higher-order computation identically!
lk-opaque-signed-naturality :
  ∀ e π r s →
  evalTerm e (conjFun (canonRep (projectSigned π)) (applyRule r)) s
  ≡ conjFun π (evalTerm e (applyRule r)) s
lk-opaque-signed-naturality e π r s =
  trans (lk-equiv-extensional e
          (opaque-quotient-exact-for-any-commuting π (applyRule r) (signed-commutes-comp r)) s)
        (sym (lk-equiv-frame-natural e π (applyRule r) s))

-- =========================================================================
-- 3. ORBIT-BLOCK IMPRIMITIVITY CAGE & SYMMETRY-BREAKING ESCAPE (tau01 vs tauAnti)
-- =========================================================================

tauAnti : State → State
tauAnti (false , false) = (true  , true)
tauAnti (true  , true)  = (false , false)
tauAnti (false , true)  = (false , true)
tauAnti (true  , false) = (true  , false)

tauAnti-commutes-comp : CommutesComp tauAnti
tauAnti-commutes-comp (false , false) = refl
tauAnti-commutes-comp (false , true)  = refl
tauAnti-commutes-comp (true  , false) = refl
tauAnti-commutes-comp (true  , true)  = refl

tau01 : State → State
tau01 (false , false) = (false , true)
tau01 (false , true)  = (false , false)
tau01 (true  , x1)    = (true  , x1)

tau01-involutive : ∀ s → tau01 (tau01 s) ≡ s
tau01-involutive (false , false) = refl
tau01-involutive (false , true)  = refl
tau01-involutive (true  , false) = refl
tau01-involutive (true  , true)  = refl

data SymGen : Set where
  gSigned : Rule → SymGen
  gAnti   : SymGen

evalSymGen : SymGen → State → State
evalSymGen (gSigned r) = applyRule r
evalSymGen gAnti       = tauAnti

data GenWord : Set where
  wId   : GenWord
  wGen  : SymGen → GenWord
  wComp : GenWord → GenWord → GenWord

evalGenWord : GenWord → State → State
evalGenWord wId           s = s
evalGenWord (wGen g)      s = evalSymGen g s
evalGenWord (wComp w2 w1) s = evalGenWord w2 (evalGenWord w1 s)

lk-signed-words-trapped : ∀ w → CommutesComp (evalGenWord w)
lk-signed-words-trapped wId           s = refl
lk-signed-words-trapped (wGen (gSigned r)) s = signed-commutes-comp r s
lk-signed-words-trapped (wGen gAnti)  s = tauAnti-commutes-comp s
lk-signed-words-trapped (wComp w2 w1) s =
  trans (lk-signed-words-trapped w2 (evalGenWord w1 s))
        (cong (evalGenWord w2) (lk-signed-words-trapped w1 s))

state-10-neq-11 : ¬ (_≡_ {State} (true , false) (true , true))
state-10-neq-11 ()

-- Theorem 3: tau01 is PROVABLY UNREACHABLE from any finite word over B_2 U {tauAnti}!
lk-tau01-unreachable-from-sym :
  ¬ (Σ GenWord (λ w → ∀ s → evalGenWord w s ≡ tau01 s))
lk-tau01-unreachable-from-sym (w ,s eq) =
  state-10-neq-11
    (trans (cong comp (sym (eq (false , false))))
           (trans (lk-signed-words-trapped w (false , false))
                  (eq (true , true))))

-- =========================================================================
-- 4. EXPANSION BREAKS OPACITY (+1 BIT RESTORES EXACTNESS)
-- =========================================================================

state-01-neq-00 : ¬ (_≡_ {State} (false , true) (false , false))
state-01-neq-00 ()

-- Theorem 4A: Admitting tau01 breaks the 2-bit offline opaque cut!
lk-offline-2bit-fails-tau01 :
  ¬ (Σ (SignedClass → State → State)
       (λ R → ∀ π s → R (projectSigned π) s ≡ conjFun π tau01 s))
lk-offline-2bit-fails-tau01 (R ,s ok) =
  state-01-neq-00 (trans (sym (ok idFrame (false , false))) (ok compFrame (false , false)))

-- Theorem 4B: Retaining +1 orientation bit (or 1-bit late callback) restores ALL EquivTerm calls!
lk-3bit-restores-exactness :
  ∀ e π f s →
  evalTerm e (conjFun (reconstructFrame (projectSigned π) (fst (snd π))) f) s
  ≡ conjFun π (evalTerm e f) s
lk-3bit-restores-exactness e π f s
  rewrite reconstruct-exact π = sym (lk-equiv-frame-natural e π f s)

-- =========================================================================
-- 5. Q1 NO-CALLBACK SINGLE-INPUT EXTENSIONAL OBSTRUCTION
-- =========================================================================

state-10-neq-01 : ¬ (_≡_ {State} (true , false) (false , true))
state-10-neq-01 ()

lk-extensional-single-input-fails :
  ¬ (Σ (State → Frame → State → State)
       (λ D → ∀ r π s → D (applyRule r (false , false)) π s ≡ conjFun π (applyRule r) s))
lk-extensional-single-input-fails (D ,s ok) =
  state-10-neq-01 (trans (sym (ok idRule idFrame (true , false)))
                         (ok swapRule idFrame (true , false)))

-- =========================================================================
-- 6. THREE INTEGRATED NEGATIVE CONTROLS (EACH DROPS ONE LOAD-BEARING PREMISE)
-- =========================================================================

-- Control A (Drop Equivariance): Isolated local constant breaks frame naturality!
constFalse : (State → State) → State → State
constFalse _ _ = (false , false)

state-11-neq-00 : ¬ (_≡_ {State} (true , true) (false , false))
state-11-neq-00 ()

lk-neg-constFalse-breaks-naturality :
  ¬ (∀ π f s → conjFun π (constFalse f) s ≡ constFalse (conjFun π f) s)
lk-neg-constFalse-breaks-naturality nat =
  state-11-neq-00 (nat compFrame (λ x → x) (false , false))

-- Control B (Drop Isolation): Raw syntax peeking breaks Law 1 extensionality!
data RawWord : Set where
  emptyW : RawWord
  consT  : RawWord → RawWord

evalRaw : RawWord → State → State
evalRaw emptyW    s = s
evalRaw (consT w) s = tau01 (evalRaw w s)

raw-words-same-fn : ∀ s → evalRaw emptyW s ≡ evalRaw (consT (consT emptyW)) s
raw-words-same-fn s = sym (tau01-involutive s)

peekWord : RawWord → Bool
peekWord emptyW    = false
peekWord (consT _) = true

lk-neg-peekWord-breaks-extensionality :
  ¬ (peekWord emptyW ≡ peekWord (consT (consT emptyW)))
lk-neg-peekWord-breaks-extensionality ()

-- Control C (Drop Asymmetric Demand): Adjoining tauAnti instead of tau01 leaves 2-bit opacity 100% INTACT!
lk-antipodal-stays-exact-on-2bit :
  ∀ e π s →
  evalTerm e (conjFun (canonRep (projectSigned π)) tauAnti) s
  ≡ conjFun π (evalTerm e tauAnti) s
lk-antipodal-stays-exact-on-2bit e π s =
  trans (lk-equiv-extensional e
          (opaque-quotient-exact-for-any-commuting π tauAnti tauAnti-commutes-comp) s)
        (sym (lk-equiv-frame-natural e π tauAnti s))
