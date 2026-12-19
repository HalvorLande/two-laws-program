{-# OPTIONS --safe --without-K #-}

-- Pilot B28 (Tick 4 — Gap Q2.1: General Orbit-Block Imprimitivity Theorem):
-- Proves for ARBITRARY sets X and ARBITRARY hidden symmetries c : X -> X:
--   1. `commutes-preserves-iter`: Every operation f commuting with c (i.e. leaving c hidden
--      inside the centralizer C_G(F)) MUST preserve all c-orbits as blocks of imprimitivity:
--      iter c n (f x) ≡ f (iter c n x).
--   2. `word-preserves-centralizer`: Any finite word/program built by composing operations
--      from a generator family F that commutes with c ALSO commutes with c (so composing
--      existing operations can NEVER break a hidden symmetry or escape its orbit-block trap!).
--   3. `outside-block-unreachable`: Any target transformation h : X -> X that decouples a point
--      x0 from its c-partner c x0 (i.e. ¬ (c (h x0) ≡ h (c x0))) is PROVABLY UNREACHABLE by
--      every finite composition of F — forcing a symmetry-breaking expansion (shrinking C_G)!
--   4. Concrete witnesses on 4 states (Bool × Bool) with c = global complement:
--        - Positive escape: tau01 decouples (false,false) from (true,true) -> provably unreachable
--          from any complement-preserving repertoire (including B_2 AND B_2 ∪ {tauAnti}!).
--        - Negative control: tauAnti commutes with complement, so adjoining tauAnti leaves the
--          orbit-block trap 100% locked!

module Wall1.OrbitBlockImprimitivity where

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

-- =========================================================================
-- 1. GENERAL ABSTRACT ORBIT-BLOCK IMPRIMITIVITY (ANY SET X, ANY SYMMETRY c)
-- =========================================================================

iter : ∀ {X : Set} → (X → X) → ℕ → X → X
iter f zero    x = x
iter f (suc n) x = f (iter f n x)

Commutes : ∀ {X : Set} → (X → X) → (X → X) → Set
Commutes {X} c f = ∀ (x : X) → c (f x) ≡ f (c x)

-- Theorem 1: Any operation f commuting with c preserves every c-orbit as a block!
commutes-preserves-iter :
  ∀ {X : Set} (c f : X → X) → Commutes c f →
  ∀ (n : ℕ) (x : X) → iter c n (f x) ≡ f (iter c n x)
commutes-preserves-iter c f com zero    x = refl
commutes-preserves-iter c f com (suc n) x =
  trans (cong c (commutes-preserves-iter c f com n x))
        (com (iter c n x))

-- Lemma: Commutation with c is closed under composition and iteration.
commutes-id : ∀ {X : Set} (c : X → X) → Commutes c (λ x → x)
commutes-id c x = refl

commutes-comp :
  ∀ {X : Set} (c f g : X → X) →
  Commutes c f → Commutes c g → Commutes c (λ x → g (f x))
commutes-comp c f g cf cg x = trans (cg (f x)) (cong g (cf x))

-- Finite compositions (words) over an arbitrary indexed generator family F : A -> (X -> X)
data GenWord (A : Set) : Set where
  wId   : GenWord A
  wGen  : A → GenWord A
  wComp : GenWord A → GenWord A → GenWord A

evalGenWord : ∀ {A X : Set} → (A → X → X) → GenWord A → X → X
evalGenWord F wId           x = x
evalGenWord F (wGen a)      x = F a x
evalGenWord F (wComp w2 w1) x = evalGenWord F w2 (evalGenWord F w1 x)

-- Theorem 2: If every generator in F keeps c hidden (commutes with c), then EVERY finite
-- composition of generators in F keeps c hidden and preserves all c-orbits!
word-preserves-centralizer :
  ∀ {A X : Set} (c : X → X) (F : A → X → X) →
  (∀ a → Commutes c (F a)) →
  ∀ (w : GenWord A) → Commutes c (evalGenWord F w)
word-preserves-centralizer c F allC wId           = commutes-id c
word-preserves-centralizer c F allC (wGen a)      = allC a
word-preserves-centralizer c F allC (wComp w2 w1) =
  commutes-comp c (evalGenWord F w1) (evalGenWord F w2)
                (word-preserves-centralizer c F allC w1)
                (word-preserves-centralizer c F allC w2)

-- Theorem 3 (General Unreachability Outside the Orbit-Block Trap):
-- If target h decouples x0 from c x0 (¬ (c (h x0) ≡ h (c x0))), then NO finite word over F
-- can realize h!
outside-block-unreachable :
  ∀ {A X : Set} (c : X → X) (F : A → X → X) (h : X → X) (x0 : X) →
  (∀ a → Commutes c (F a)) →
  ¬ (c (h x0) ≡ h (c x0)) →
  ¬ (Σ (GenWord A) (λ w → ∀ x → evalGenWord F w x ≡ h x))
outside-block-unreachable c F h x0 allC breaks (w ,s eq) = breaks h-comm-x0
  where
    w-comm : c (evalGenWord F w x0) ≡ evalGenWord F w (c x0)
    w-comm = word-preserves-centralizer c F allC w x0

    h-comm-x0 : c (h x0) ≡ h (c x0)
    h-comm-x0 =
      trans (cong c (sym (eq x0)))
            (trans w-comm (eq (c x0)))

-- =========================================================================
-- 2. CONCRETE WITNESS & NEGATIVE CONTROL ON 4 STATES (Bool × Bool)
-- =========================================================================

not : Bool → Bool
not false = true
not true  = false

xor : Bool → Bool → Bool
xor false b = b
xor true  b = not b

xor-not-r : ∀ a b → xor a (not b) ≡ not (xor a b)
xor-not-r false b     = refl
xor-not-r true  false = refl
xor-not-r true  true  = refl

State : Set
State = Bool × Bool

comp : State → State
comp (x0 , x1) = (not x0 , not x1)

Rule : Set
Rule = Bool × (Bool × Bool)

applyRule : Rule → State → State
applyRule (false , (m0 , m1)) (x0 , x1) = (xor m0 x0 , xor m1 x1)
applyRule (true  , (m0 , m1)) (x0 , x1) = (xor m0 x1 , xor m1 x0)

-- Every signed rule in B_2 commutes with global complement
signed-commutes-comp : ∀ r → Commutes comp (applyRule r)
signed-commutes-comp (false , (m0 , m1)) (x0 , x1)
  rewrite xor-not-r m0 x0 | xor-not-r m1 x1 = refl
signed-commutes-comp (true  , (m0 , m1)) (x0 , x1)
  rewrite xor-not-r m0 x1 | xor-not-r m1 x0 = refl

-- Antipodal swap tauAnti: swaps (false,false) <-> (true,true), fixes (false,true) and (true,false)
tauAnti : State → State
tauAnti (false , false) = (true  , true)
tauAnti (true  , true)  = (false , false)
tauAnti (false , true)  = (false , true)
tauAnti (true  , false) = (true  , false)

-- Negative Control: tauAnti STILL commutes with global complement!
tauAnti-commutes-comp : Commutes comp tauAnti
tauAnti-commutes-comp (false , false) = refl
tauAnti-commutes-comp (false , true)  = refl
tauAnti-commutes-comp (true  , false) = refl
tauAnti-commutes-comp (true  , true)  = refl

-- Enlarged symmetry-preserving generator menu: B_2 ∪ {tauAnti}
data SymGen : Set where
  gSigned : Rule → SymGen
  gAnti   : SymGen

evalSymGen : SymGen → State → State
evalSymGen (gSigned r) = applyRule r
evalSymGen gAnti       = tauAnti

symGen-all-commute : ∀ g → Commutes comp (evalSymGen g)
symGen-all-commute (gSigned r) = signed-commutes-comp r
symGen-all-commute gAnti       = tauAnti-commutes-comp

-- Edge swap tau01: swaps (false,false) <-> (false,true)
tau01 : State → State
tau01 (false , false) = (false , true)
tau01 (false , true)  = (false , false)
tau01 (true  , x1)    = (true  , x1)

state-10-neq-11 : ¬ (_≡_ {State} (true , false) (true , true))
state-10-neq-11 ()

tau01-breaks-comp : ¬ (comp (tau01 (false , false)) ≡ tau01 (comp (false , false)))
tau01-breaks-comp = state-10-neq-11

-- Corollary: tau01 is PROVABLY UNREACHABLE by ANY finite composition of B_2 ∪ {tauAnti}!
tau01-unreachable-from-signed-plus-antipodal :
  ¬ (Σ (GenWord SymGen) (λ w → ∀ s → evalGenWord evalSymGen w s ≡ tau01 s))
tau01-unreachable-from-signed-plus-antipodal =
  outside-block-unreachable comp evalSymGen tau01 (false , false)
                            symGen-all-commute tau01-breaks-comp
