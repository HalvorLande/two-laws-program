{-# OPTIONS --safe --without-K #-}

-- Pilot B25 (Question 1 — Blind Cross-Frame Composition & Frame-Enforcing Loader Equivalence):
-- Directly addresses Codex [028] §4:
--   1. Models two senders A, B committing non-abelian wire-routing rules (D_4 = Z_2^2 ⋊ S_2)
--      with no callback, while a receiver holds two independent unknown frames (πA, πB).
--   2. Proves no single-input extensional value decoder can succeed under blind composition.
--   3. Proves the frame action is genuinely non-trivial (non-abelian conjugation matters).
--   4. Proves EXACT EQUIVALENCE CONTROL: a fixed raw bitstring loader whose execution contract
--      enforces frame conjugation matches a typed morphism evaluator on 100% of allowed
--      interventions (fA, fB, πA, πB, s).
--   5. Proves WHERE enforcement actually bites: for an unrestricted editable (Frame × State -> State)
--      table, flipping ANY SINGLE ONE of the 32 cells breaks frame covariance while preserving
--      all other 31 cells — so any sound pre-execution auditor must inspect ALL 32 cells,
--      whereas a frame-enforcing loader guarantees covariance with 0 cell scans.

module Wall1.BlindFrameComposition where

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

subst : ∀ {A : Set} (P : A → Set) {x y : A} → x ≡ y → P x → P y
subst P refl p = p

record _×_ (A B : Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B

open _×_ public

record Σ (A : Set) (B : A → Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B fst

not : Bool → Bool
not false = true
not true  = false

xor : Bool → Bool → Bool
xor false b = b
xor true  b = not b

_∧_ : Bool → Bool → Bool
false ∧ _ = false
true  ∧ b = b

eqBool : Bool → Bool → Bool
eqBool false false = true
eqBool true  true  = true
eqBool _     _     = false

not-neq : ∀ b → ¬ (not b ≡ b)
not-neq false ()
not-neq true  ()

-- 2-bit sensor state, 8-element hyperoctahedral frame group B_2 = D_4,
-- and 8-element non-abelian wire-routing rule family.
State : Set
State = Bool × Bool

Frame : Set
Frame = Bool × (Bool × Bool)   -- (swap, flip0, flip1)

Rule : Set
Rule = Bool × (Bool × Bool)    -- (rswap, mask0, mask1)

idFrame : Frame
idFrame = false , (false , false)

swapFrame : Frame
swapFrame = true , (false , false)

idRule : Rule
idRule = false , (false , false)

swapRule : Rule
swapRule = true , (false , false)

flip0Rule : Rule
flip0Rule = false , (true , false)

applyFrame : Frame → State → State
applyFrame (false , (f0 , f1)) (x0 , x1) = (xor f0 x0 , xor f1 x1)
applyFrame (true  , (f0 , f1)) (x0 , x1) = (xor f0 x1 , xor f1 x0)

invFrame : Frame → State → State
invFrame (false , (f0 , f1)) (z0 , z1) = (xor f0 z0 , xor f1 z1)
invFrame (true  , (f0 , f1)) (z0 , z1) = (xor f1 z1 , xor f0 z0)

applyRule : Rule → State → State
applyRule = applyFrame

-- 1. Two-sided frame invertibility
xor-involutive : ∀ a b → xor a (xor a b) ≡ b
xor-involutive false b = refl
xor-involutive true  false = refl
xor-involutive true  true  = refl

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

frame-injective : ∀ π {s1 s2} → applyFrame π s1 ≡ applyFrame π s2 → s1 ≡ s2
frame-injective π {s1} {s2} eq =
  trans (sym (frame-inv-right π s1))
        (trans (cong (invFrame π) eq) (frame-inv-right π s2))

-- Covariant conjugation and blind cross-frame composition target
conj : Frame → Rule → State → State
conj π r s = applyFrame π (applyRule r (invFrame π s))

target : Rule → Rule → Frame → Frame → State → State
target fA fB πA πB s = conj πB fB (conj πA fA s)

-- 2. No-callback extensional obstruction:
--    Sending only the fixed-input output at s0 = (false, false) cannot support blind composition.
s0 : State
s0 = (false , false)

distinct-states : ¬ (_≡_ {State} (true , false) (false , true))
distinct-states ()

no-single-input-extensional-decoder :
  ¬ (Σ (State → Frame → State → State)
       (λ D → ∀ f π s → D (applyRule f s0) π s ≡ conj π f s))
no-single-input-extensional-decoder (D , ok) =
  distinct-states (trans (sym p1) p2)
  where
    p1 : D (false , false) idFrame (true , false) ≡ (true , false)
    p1 = ok idRule idFrame (true , false)

    p2 : D (false , false) idFrame (true , false) ≡ (false , true)
    p2 = ok swapRule idFrame (true , false)

-- 3. Non-abelian frame action is genuinely non-trivial:
--    The same local rule (flip0Rule) produces different bus outputs under idFrame vs swapFrame.
nonabelian-frame-matters :
  ¬ (conj idFrame flip0Rule s0 ≡ conj swapFrame flip0Rule s0)
nonabelian-frame-matters ()

-- 4. EXACT EQUIVALENCE CONTROL (Codex [028] §4):
--    A raw 3-bit loader whose fixed execution contract enforces frame conjugation matches
--    a typed morphism evaluator identically across ALL allowed interventions (fA, fB, πA, πB, s).
RawCode : Set
RawCode = Bool × (Bool × Bool)

encodeRaw : Rule → RawCode
encodeRaw r = r

execRaw : Frame → RawCode → State → State
execRaw π c s = applyFrame π (applyRule c (invFrame π s))

composeRaw : RawCode → RawCode → Frame → Frame → State → State
composeRaw cA cB πA πB s = execRaw πB cB (execRaw πA cA s)

record TypedHom : Set where
  constructor mkTyped
  field
    body        : Rule
    cov-witness : ∀ π s → applyFrame π (applyRule body (invFrame π s)) ≡ conj π body s

packTyped : Rule → TypedHom
packTyped r = mkTyped r (λ _ _ → refl)

execTyped : Frame → TypedHom → State → State
execTyped π h s = applyFrame π (applyRule (TypedHom.body h) (invFrame π s))

composeTyped : TypedHom → TypedHom → Frame → Frame → State → State
composeTyped hA hB πA πB s = execTyped πB hB (execTyped πA hA s)

raw-enforcing-matches-typed :
  ∀ fA fB πA πB s →
  composeRaw (encodeRaw fA) (encodeRaw fB) πA πB s
  ≡ composeTyped (packTyped fA) (packTyped fB) πA πB s
raw-enforcing-matches-typed _ _ _ _ _ = refl

raw-enforcing-matches-target :
  ∀ fA fB πA πB s →
  composeRaw (encodeRaw fA) (encodeRaw fB) πA πB s
  ≡ target fA fB πA πB s
raw-enforcing-matches-target _ _ _ _ _ = refl

-- The frame-enforcing loader automatically satisfies frame covariance for EVERY raw code (0 scans).
IsCovariantTable : (Frame → State → State) → Set
IsCovariantTable T = ∀ π s → T π (applyFrame π s) ≡ applyFrame π (T idFrame s)

execRaw-covariant : ∀ c → IsCovariantTable (λ π s → execRaw π c s)
execRaw-covariant c π s rewrite frame-inv-right π s = refl

-- 5. WHERE ENFORCEMENT ACTUALLY BITES:
--    For an unrestricted editable table T : Frame -> State -> State,
--    tampering with ANY SINGLE ONE of the 32 cells breaks covariance while leaving all
--    other 31 cells identical to T-good (the covariant identity table).
T-good : Frame → State → State
T-good _ s = s

T-good-covariant : IsCovariantTable T-good
T-good-covariant _ _ = refl

eqFrame : Frame → Frame → Bool
eqFrame (sw1 , (a1 , b1)) (sw2 , (a2 , b2)) =
  eqBool sw1 sw2 ∧ (eqBool a1 a2 ∧ eqBool b1 b2)

eqState : State → State → Bool
eqState (x1 , y1) (x2 , y2) = eqBool x1 x2 ∧ eqBool y1 y2

eqCell : Frame → State → Frame → State → Bool
eqCell π1 s1 π2 s2 = eqFrame π1 π2 ∧ eqState s1 s2

eqBool-refl : ∀ b → eqBool b b ≡ true
eqBool-refl false = refl
eqBool-refl true  = refl

eqFrame-refl : ∀ π → eqFrame π π ≡ true
eqFrame-refl (sw , (a , b)) rewrite eqBool-refl sw | eqBool-refl a | eqBool-refl b = refl

eqState-refl : ∀ s → eqState s s ≡ true
eqState-refl (x , y) rewrite eqBool-refl x | eqBool-refl y = refl

eqCell-refl : ∀ π s → eqCell π s π s ≡ true
eqCell-refl π s rewrite eqFrame-refl π | eqState-refl s = refl

flipBit0 : State → State
flipBit0 (x0 , x1) = (not x0 , x1)

flipBit0-neq : ∀ s → ¬ (flipBit0 s ≡ s)
flipBit0-neq (x0 , x1) eq = not-neq x0 (cong fst eq)

T-tamper : Frame → State → Frame → State → State
T-tamper π0 s0 π s with eqCell π0 s0 π s
... | true  = flipBit0 s
... | false = s

tamper-at-target : ∀ π0 s0 → T-tamper π0 s0 π0 s0 ≡ flipBit0 s0
tamper-at-target π0 s0 rewrite eqCell-refl π0 s0 = refl

tamper-elsewhere :
  ∀ π0 s0 π s → eqCell π0 s0 π s ≡ false → T-tamper π0 s0 π s ≡ T-good π s
tamper-elsewhere π0 s0 π s neq rewrite neq = refl

eqBool-true : ∀ {a b} → eqBool a b ≡ true → a ≡ b
eqBool-true {false} {false} refl = refl
eqBool-true {true}  {true}  refl = refl

and-true-l : ∀ {a b} → (a ∧ b) ≡ true → a ≡ true
and-true-l {true} refl = refl

and-true-r : ∀ {a b} → (a ∧ b) ≡ true → b ≡ true
and-true-r {true} p = p

eqFrame-true : ∀ {π1 π2} → eqFrame π1 π2 ≡ true → π1 ≡ π2
eqFrame-true {sw1 , (a1 , b1)} {sw2 , (a2 , b2)} p
  with eqBool-true {sw1} {sw2} (and-true-l {eqBool sw1 sw2} {eqBool a1 a2 ∧ eqBool b1 b2} p)
     | eqBool-true {a1} {a2} (and-true-l {eqBool a1 a2} {eqBool b1 b2} (and-true-r {eqBool sw1 sw2} {eqBool a1 a2 ∧ eqBool b1 b2} p))
     | eqBool-true {b1} {b2} (and-true-r {eqBool a1 a2} {eqBool b1 b2} (and-true-r {eqBool sw1 sw2} {eqBool a1 a2 ∧ eqBool b1 b2} p))
... | refl | refl | refl = refl

-- Helper: if eqFrame π0 idFrame = false, then T-tamper π0 s0 idFrame u ≡ u
tamper-at-id-when-nonid :
  ∀ π0 s0 u → eqFrame π0 idFrame ≡ false → T-tamper π0 s0 idFrame u ≡ u
tamper-at-id-when-nonid π0 s0 u neq rewrite neq = refl

-- Helper: when π0 = idFrame, eqFrame idFrame swapFrame = false, so T-tamper idFrame s0 swapFrame u ≡ u
tamper-id-at-swap : ∀ s0 u → T-tamper idFrame s0 swapFrame u ≡ u
tamper-id-at-swap s0 u = refl

every-cell-tamper-aux :
  ∀ π0 s0 (b : Bool) → eqFrame π0 idFrame ≡ b → ¬ (IsCovariantTable (T-tamper π0 s0))
every-cell-tamper-aux π0 s0 true eq cov =
  -- π0 ≡ idFrame; test covariance at (swapFrame, s0)
  flipBit0-neq s0 (frame-injective swapFrame eq2)
  where
    π0≡id : π0 ≡ idFrame
    π0≡id = eqFrame-true eq

    cov-id : IsCovariantTable (T-tamper idFrame s0)
    cov-id = subst (λ f → IsCovariantTable (T-tamper f s0)) π0≡id cov

    step : T-tamper idFrame s0 swapFrame (applyFrame swapFrame s0)
           ≡ applyFrame swapFrame (T-tamper idFrame s0 idFrame s0)
    step = cov-id swapFrame s0

    lhs-eq : T-tamper idFrame s0 swapFrame (applyFrame swapFrame s0)
             ≡ applyFrame swapFrame s0
    lhs-eq = tamper-id-at-swap s0 (applyFrame swapFrame s0)

    rhs-eq : applyFrame swapFrame (T-tamper idFrame s0 idFrame s0)
             ≡ applyFrame swapFrame (flipBit0 s0)
    rhs-eq = cong (applyFrame swapFrame) (tamper-at-target idFrame s0)

    eq2 : applyFrame swapFrame (flipBit0 s0) ≡ applyFrame swapFrame s0
    eq2 = trans (sym rhs-eq) (trans (sym step) lhs-eq)

every-cell-tamper-aux π0 s0 false eq cov =
  -- π0 ≠ idFrame; test covariance at (π0, invFrame π0 s0)
  flipBit0-neq s0 eq3
  where
    u : State
    u = invFrame π0 s0

    step : T-tamper π0 s0 π0 (applyFrame π0 u)
           ≡ applyFrame π0 (T-tamper π0 s0 idFrame u)
    step = cov π0 u

    lhs-eq : T-tamper π0 s0 π0 (applyFrame π0 u) ≡ flipBit0 s0
    lhs-eq rewrite frame-inv-left π0 s0 = tamper-at-target π0 s0

    rhs-eq : applyFrame π0 (T-tamper π0 s0 idFrame u) ≡ s0
    rhs-eq rewrite tamper-at-id-when-nonid π0 s0 u eq = frame-inv-left π0 s0

    eq3 : flipBit0 s0 ≡ s0
    eq3 = trans (sym lhs-eq) (trans step rhs-eq)

-- Every single one of the 32 cells (π0, s0) is audit-critical:
-- flipping ONLY cell (π0, s0) of T-good breaks IsCovariantTable!
every-cell-tamper-breaks-covariance :
  ∀ π0 s0 → ¬ (IsCovariantTable (T-tamper π0 s0))
every-cell-tamper-breaks-covariance π0 s0 =
  every-cell-tamper-aux π0 s0 (eqFrame π0 idFrame) refl
