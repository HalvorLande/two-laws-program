{-# OPTIONS --safe --without-K #-}

module Wall1.ConcurrentSelfContainment where

-- Adversarial probe testing what happens when two missing architectural
-- ingredients are added directly to the FlatIndependence countermodel:
--   Probe A: Concurrent Becoming (asynchronous local commits + late reconciliation)
--   Probe B: Reflexive Self-Containment (internal representation of admissibility)
-- Alongside explicit machine-checked controls showing which loopholes survive.

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.SelfContainmentGenerativity using
  (⊥; ⊥-elim; ¬_; ⊤; tt; _×_; _,_; _⊎_; inl; inr; cong; sym; trans; subst
  ; _≤_; z≤n; s≤s; ≤-refl; ≤-trans; Fin; fzero; fsuc; fin-inj-le; Injective)

open import Wall1.FlatHistory
import Wall1.FlatTypes as T
import Wall1.FlatCapacity as C

------------------------------------------------------------------------
-- Helpers
------------------------------------------------------------------------

private
  not : Bool → Bool
  not false = true
  not true = false

  not-neq : ∀ b → ¬ (b ≡ not b)
  not-neq false ()
  not-neq true ()

  b-eq : Bool → Bool → Bool
  b-eq false false = true
  b-eq true  true  = true
  b-eq _     _     = false

  b-eq-sound : ∀ x y → b-eq x y ≡ true → x ≡ y
  b-eq-sound false false refl = refl
  b-eq-sound true  true  refl = refl

  b-eq-refl : ∀ x → b-eq x x ≡ true
  b-eq-refl false = refl
  b-eq-refl true  = refl

  and : Bool → Bool → Bool
  and true  b = b
  and false _ = false

  and-l : ∀ a b → and a b ≡ true → a ≡ true
  and-l true _ refl = refl

  and-r : ∀ a b → and a b ≡ true → b ≡ true
  and-r true true refl = refl

  next-tip : ∀ s x → head (log (push s x)) ≡ x
  next-tip s x rewrite written s x = refl

  3-not-≤-2 : ¬ (3 ≤ 2)
  3-not-≤-2 (s≤s (s≤s ()))

  4-not-≤-2 : ¬ (4 ≤ 2)
  4-not-≤-2 (s≤s (s≤s ()))

  code-to-fin2 : ∀ {n} (A : T.Code n) → T.El A → Fin 2
  code-to-fin2 T.unit     _     = fzero
  code-to-fin2 T.response false = fzero
  code-to-fin2 T.response true  = fsuc fzero

  code-to-fin2-inj : ∀ {n} (A : T.Code n) → Injective (code-to-fin2 A)
  code-to-fin2-inj T.unit {x} {y} _ =
    trans (T.initial-value x) (sym (T.initial-value y))
  code-to-fin2-inj T.response {false} {false} refl = refl
  code-to-fin2-inj T.response {true}  {true}  refl = refl

  no-embed-3 : ∀ {n} (A : T.Code n) (f : Fin 3 → T.El A) → ¬ Injective f
  no-embed-3 A f inj = 3-not-≤-2 (fin-inj-le (λ i → code-to-fin2 A (f i)) comp-inj)
    where
    comp-inj : Injective (λ i → code-to-fin2 A (f i))
    comp-inj e = inj (code-to-fin2-inj A e)

  no-embed-4 : ∀ {n} (A : T.Code n) (f : Fin 4 → T.El A) → ¬ Injective f
  no-embed-4 A f inj = 4-not-≤-2 (fin-inj-le (λ i → code-to-fin2 A (f i)) comp-inj)
    where
    comp-inj : Injective (λ i → code-to-fin2 A (f i))
    comp-inj e = inj (code-to-fin2-inj A e)

------------------------------------------------------------------------
-- PROBE A: Concurrent Becoming on FlatHistory & FlatTypes
------------------------------------------------------------------------

-- Theorem A1 (Asymmetric Global-Lock Obstruction):
-- If Alice and Bob concurrently issue distinct legal seals from the same
-- ancestor state s, FlatHistory's sequential integration can NEVER accept
-- both serializations [issue s x, issue s y] and [issue s y, issue s x].
asymmetric-lock : ∀ s x y → ¬ (x ≡ y) →
  ¬ (Legal s (issue s x ∷ issue s y ∷ []) ×
     Legal s (issue s y ∷ issue s x ∷ []))
asymmetric-lock s x y apart ((_ , (ok-xy , _)) , (_ , (ok-yx , _))) =
  apart (trans x≡tip (sym y≡tip))
  where
  -- ok-xy : issue s y ≡ issue (push s x) y
  -- Taking tip gives: head (log s) ≡ head (log (push s x)) ≡ x
  x≡tip : x ≡ head (log s)
  x≡tip = trans (sym (next-tip s x)) (sym (cong tip ok-xy))

  y≡tip : y ≡ head (log s)
  y≡tip = trans (sym (next-tip s y)) (sym (cong tip ok-yx))

-- Theorem A2 (Total Concurrent Deadlock):
-- Whenever Alice commits a fresh bit different from the ancestor tip,
-- NO concurrent sibling seal from s can be sequentially appended after it.
no-second-after-flip : ∀ s x y → ¬ (x ≡ head (log s)) →
  ¬ Legal s (issue s x ∷ issue s y ∷ [])
no-second-after-flip s x y flipped (_ , (ok-xy , _)) =
  flipped (trans (sym (next-tip s x)) (sym (cong tip ok-xy)))

-- Concrete witness right at the root: two legal concurrent commits
-- writing `true` deadlock in BOTH orders!
root-total-deadlock :
  ¬ Legal root (issue root true ∷ issue root true ∷ [])
root-total-deadlock = no-second-after-flip root true true (λ ())

-- Theorem A3 (Labeled AND Anonymous Concurrent Reconciliation Break FlatTypes):
-- Even reconciling two concurrent binary commitments into a single small
-- carrier A : T.Code n is impossible in FlatTypes — not only for labeled
-- sites (4 outcomes), but ALSO for anonymous / unordered sites (3 multisets).

-- Labeled concurrent reconciliation (Bool × Bool → El A)
record LabeledMerge (n : Nat) : Set where
  field
    carrier  : T.Code n
    join     : Bool → Bool → T.El carrier
    recoverL : T.El carrier → Bool
    recoverR : T.El carrier → Bool
    keepL    : ∀ x y → recoverL (join x y) ≡ x
    keepR    : ∀ x y → recoverR (join x y) ≡ y

no-flat-labeled-merge : ∀ n → ¬ LabeledMerge n
no-flat-labeled-merge n m = no-embed-4 (LabeledMerge.carrier m) embed inj
  where
  open LabeledMerge m
  embed : Fin 4 → T.El carrier
  embed fzero                      = join false false
  embed (fsuc fzero)               = join false true
  embed (fsuc (fsuc fzero))        = join true  false
  embed (fsuc (fsuc (fsuc fzero))) = join true  true

  eq-pair : ∀ {x1 y1 x2 y2} → join x1 y1 ≡ join x2 y2 → (x1 ≡ x2) × (y1 ≡ y2)
  eq-pair {x1} {y1} {x2} {y2} e =
    trans (sym (keepL x1 y1)) (trans (cong recoverL e) (keepL x2 y2)) ,
    trans (sym (keepR x1 y1)) (trans (cong recoverR e) (keepR x2 y2))

  inj : Injective embed
  inj {fzero}                      {fzero}                      _ = refl
  inj {fzero}                      {fsuc fzero}                 e with eq-pair e
  ... | _ , ()
  inj {fzero}                      {fsuc (fsuc fzero)}          e with eq-pair e
  ... | () , _
  inj {fzero}                      {fsuc (fsuc (fsuc fzero))}   e with eq-pair e
  ... | () , _
  inj {fsuc fzero}                 {fzero}                      e with eq-pair e
  ... | _ , ()
  inj {fsuc fzero}                 {fsuc fzero}                 _ = refl
  inj {fsuc fzero}                 {fsuc (fsuc fzero)}          e with eq-pair e
  ... | () , _
  inj {fsuc fzero}                 {fsuc (fsuc (fsuc fzero))}   e with eq-pair e
  ... | () , _
  inj {fsuc (fsuc fzero)}          {fzero}                      e with eq-pair e
  ... | () , _
  inj {fsuc (fsuc fzero)}          {fsuc fzero}                 e with eq-pair e
  ... | () , _
  inj {fsuc (fsuc fzero)}          {fsuc (fsuc fzero)}          _ = refl
  inj {fsuc (fsuc fzero)}          {fsuc (fsuc (fsuc fzero))}   e with eq-pair e
  ... | _ , ()
  inj {fsuc (fsuc (fsuc fzero))}   {fzero}                      e with eq-pair e
  ... | () , _
  inj {fsuc (fsuc (fsuc fzero))}   {fsuc fzero}                 e with eq-pair e
  ... | () , _
  inj {fsuc (fsuc (fsuc fzero))}   {fsuc (fsuc fzero)}          e with eq-pair e
  ... | _ , ()
  inj {fsuc (fsuc (fsuc fzero))}   {fsuc (fsuc (fsuc fzero))}   _ = refl

-- Anonymous (unlabeled / site-symmetric) concurrent reconciliation:
-- identifies (false, true) with (true, false), leaving 3 multiset outcomes:
-- zero-ones (FF), one-one (FT/TF), two-ones (TT). Still breaks FlatTypes!
data UnorderedPair : Set where
  bothFalse mixed bothTrue : UnorderedPair

record AnonymousMerge (n : Nat) : Set where
  field
    carrier : T.Code n
    join    : Bool → Bool → T.El carrier
    count   : T.El carrier → UnorderedPair
    cFF     : count (join false false) ≡ bothFalse
    cFT     : count (join false true)  ≡ mixed
    cTF     : count (join true  false) ≡ mixed
    cTT     : count (join true  true)  ≡ bothTrue

no-flat-anonymous-merge : ∀ n → ¬ AnonymousMerge n
no-flat-anonymous-merge n m = no-embed-3 (AnonymousMerge.carrier m) embed inj
  where
  open AnonymousMerge m
  embed : Fin 3 → T.El carrier
  embed fzero               = join false false
  embed (fsuc fzero)        = join false true
  embed (fsuc (fsuc fzero)) = join true  true

  inj : Injective embed
  inj {fzero}               {fzero}               _ = refl
  inj {fzero}               {fsuc fzero}          e with trans (sym cFF) (trans (cong count e) cFT)
  ... | ()
  inj {fzero}               {fsuc (fsuc fzero)}   e with trans (sym cFF) (trans (cong count e) cTT)
  ... | ()
  inj {fsuc fzero}          {fzero}               e with trans (sym cFT) (trans (cong count e) cFF)
  ... | ()
  inj {fsuc fzero}          {fsuc fzero}          _ = refl
  inj {fsuc fzero}          {fsuc (fsuc fzero)}   e with trans (sym cFT) (trans (cong count e) cTT)
  ... | ()
  inj {fsuc (fsuc fzero)}   {fzero}               e with trans (sym cTT) (trans (cong count e) cFF)
  ... | ()
  inj {fsuc (fsuc fzero)}   {fsuc fzero}          e with trans (sym cTT) (trans (cong count e) cFT)
  ... | ()
  inj {fsuc (fsuc fzero)}   {fsuc (fsuc fzero)}   _ = refl

-- Theorem A4 (Causal Diamond Breaks the Sequential Tree vs. 1-Bit Order Holonomy):
-- Model a two-site concurrent step from common ancestor `origin`:
--   - `onlyL x`: Alice committed x, Bob has not yet reconciled.
--   - `onlyR y`: Bob committed y, Alice has not yet reconciled.
--   - `merged x y`: commuting reconciliation (forgets execution order).
data DiamondState : Set where
  origin : DiamondState
  onlyL  : Bool → DiamondState
  onlyR  : Bool → DiamondState
  merged : Bool → Bool → DiamondState

data DiamondStep : DiamondState → DiamondState → Set where
  actL  : ∀ x → DiamondStep origin (onlyL x)
  actR  : ∀ y → DiamondStep origin (onlyR y)
  joinR : ∀ x y → DiamondStep (onlyL x) (merged x y)
  joinL : ∀ x y → DiamondStep (onlyR y) (merged x y)

-- In any sequential tree, every state has at most one predecessor.
UniquePredecessor : Set
UniquePredecessor = ∀ {a b c} → DiamondStep a c → DiamondStep b c → a ≡ b

-- Commuting concurrent reconciliation strictly breaks the tree property:
-- two distinct intermediate states share both a common past and a common future.
diamond-breaks-tree : ¬ UniquePredecessor
diamond-breaks-tree uniq with uniq (joinR false true) (joinL false true)
... | ()

-- Conversely, order-sensitive reconciliation (keeping who went first:
-- leftFirst vs rightFirst) preserves 2 distinct executions over EVERY
-- reconciled content pair (x, y) — a 2-to-1 fiber (exact 1-bit order holonomy).
data OrderTag : Set where
  leftFirst rightFirst : OrderTag

OrderedJoin : Set
OrderedJoin = OrderTag × (Bool × Bool)

content : OrderedJoin → Bool × Bool
content (_ , xy) = xy

order-holonomy-fiber : ∀ x y →
  Σ OrderedJoin (λ p → Σ OrderedJoin (λ q →
    (content p ≡ (x , y)) × (content q ≡ (x , y)) × ¬ (p ≡ q)))
order-holonomy-fiber x y =
  (leftFirst , (x , y)) , (rightFirst , (x , y)) , refl , refl , (λ ())

-- Adversarial Control A (The Decoupled-Concurrency Loophole):
-- Two parallel FlatHistory tapes with ZERO cross-site reconciliation
-- commute identically and preserve local FlatHistory validity on each site.
-- Thus concurrency WITHOUT cross-site reconciliation does NOT force geometry.
DecoupledState : Set
DecoupledState = State × State

stepSite1 : Bool → DecoupledState → DecoupledState
stepSite1 x (s1 , s2) = push s1 x , s2

stepSite2 : Bool → DecoupledState → DecoupledState
stepSite2 y (s1 , s2) = s1 , push s2 y

decoupled-commutes : ∀ x y st →
  stepSite1 x (stepSite2 y st) ≡ stepSite2 y (stepSite1 x st)
decoupled-commutes _ _ (_ , _) = refl

------------------------------------------------------------------------
-- PROBE B: Reflexive Self-Containment on FlatHistory & FlatTypes
------------------------------------------------------------------------

-- First, exhibit four reachable depth-4 states of FlatHistory achieving
-- ALL FOUR (tip, audit) frontier pairs: (F,F), (F,T), (T,F), (T,T).
wFF wFT wTF wTT : Word
wFF = false ∷ false ∷ false ∷ false ∷ []
wFT = false ∷ false ∷ true  ∷ false ∷ []
wTF = true  ∷ false ∷ false ∷ false ∷ []
wTT = true  ∷ false ∷ true  ∷ false ∷ []

sFF sFT sTF sTT : State
sFF = load wFF
sFT = load wFT
sTF = load wTF
sTT = load wTT

-- Machine-checked verification of their exact 1-step frontier seals:
frontier-FF : issue sFF false ≡ seal false false false
frontier-FF = refl

frontier-FT : issue sFT false ≡ seal false true false
frontier-FT = refl

frontier-TF : issue sTF false ≡ seal true false false
frontier-TF = refl

frontier-TT : issue sTT false ≡ seal true true false
frontier-TT = refl

-- A 1-step self-contained representation of Law 1 admissibility inside a carrier C:
record LocalSelfContained (C : Set) : Set where
  field
    repr     : State → C
    check    : C → Seal → Bool
    sound    : ∀ s a → check (repr s) a ≡ true → Allowed s a
    complete : ∀ s a → Allowed s a → check (repr s) a ≡ true

-- Helper: distinct frontier seals force distinct internal codes.
private
  distinguish-codes : ∀ {C} (sc : LocalSelfContained C) (s1 s2 : State) →
    ¬ (issue s1 false ≡ issue s2 false) →
    ¬ (LocalSelfContained.repr sc s1 ≡ LocalSelfContained.repr sc s2)
  distinguish-codes sc s1 s2 neq eq = neq ok
    where
    open LocalSelfContained sc
    h1 : check (repr s1) (issue s1 false) ≡ true
    h1 = complete s1 (issue s1 false) refl
    h2 : check (repr s2) (issue s1 false) ≡ true
    h2 = subst (λ c → check c (issue s1 false) ≡ true) eq h1
    ok : issue s1 false ≡ issue s2 false
    ok = sound s2 (issue s1 false) h2

-- Theorem B1 (1-Step Self-Containment Breaks FlatTypes at Depth 4):
-- No small carrier A : T.Code n of FlatTypes can internally represent even
-- the 1-step admissibility rule `Allowed s` of FlatHistory!
no-flat-local-self-containment : ∀ n (A : T.Code n) → ¬ LocalSelfContained (T.El A)
no-flat-local-self-containment n A sc = no-embed-4 A embed inj
  where
  open LocalSelfContained sc
  embed : Fin 4 → T.El A
  embed fzero                      = repr sFF
  embed (fsuc fzero)               = repr sFT
  embed (fsuc (fsuc fzero))        = repr sTF
  embed (fsuc (fsuc (fsuc fzero))) = repr sTT

  inj : Injective embed
  inj {fzero}                      {fzero}                      _ = refl
  inj {fzero}                      {fsuc fzero}                 e = ⊥-elim (distinguish-codes sc sFF sFT (λ ()) e)
  inj {fzero}                      {fsuc (fsuc fzero)}          e = ⊥-elim (distinguish-codes sc sFF sTF (λ ()) e)
  inj {fzero}                      {fsuc (fsuc (fsuc fzero))}   e = ⊥-elim (distinguish-codes sc sFF sTT (λ ()) e)
  inj {fsuc fzero}                 {fzero}                      e = ⊥-elim (distinguish-codes sc sFT sFF (λ ()) e)
  inj {fsuc fzero}                 {fsuc fzero}                 _ = refl
  inj {fsuc fzero}                 {fsuc (fsuc fzero)}          e = ⊥-elim (distinguish-codes sc sFT sTF (λ ()) e)
  inj {fsuc fzero}                 {fsuc (fsuc (fsuc fzero))}   e = ⊥-elim (distinguish-codes sc sFT sTT (λ ()) e)
  inj {fsuc (fsuc fzero)}          {fzero}                      e = ⊥-elim (distinguish-codes sc sTF sFF (λ ()) e)
  inj {fsuc (fsuc fzero)}          {fsuc fzero}                 e = ⊥-elim (distinguish-codes sc sTF sFT (λ ()) e)
  inj {fsuc (fsuc fzero)}          {fsuc (fsuc fzero)}          _ = refl
  inj {fsuc (fsuc fzero)}          {fsuc (fsuc (fsuc fzero))}   e = ⊥-elim (distinguish-codes sc sTF sTT (λ ()) e)
  inj {fsuc (fsuc (fsuc fzero))}   {fzero}                      e = ⊥-elim (distinguish-codes sc sTT sFF (λ ()) e)
  inj {fsuc (fsuc (fsuc fzero))}   {fsuc fzero}                 e = ⊥-elim (distinguish-codes sc sTT sFT (λ ()) e)
  inj {fsuc (fsuc (fsuc fzero))}   {fsuc (fsuc fzero)}          e = ⊥-elim (distinguish-codes sc sTT sTF (λ ()) e)
  inj {fsuc (fsuc (fsuc fzero))}   {fsuc (fsuc (fsuc fzero))}   _ = refl

-- Adversarial Control B1 (The Fin-4 Loophole for 1-Step Self-Containment):
-- A fixed 4-element table `Fin 4` DOES satisfy 1-step self-containment for
-- EVERY state at arbitrary depth! So 1-step self-containment alone stops at Fin 4.
private
  pack4 : Bool → Bool → Fin 4
  pack4 false false = fzero
  pack4 false true  = fsuc fzero
  pack4 true  false = fsuc (fsuc fzero)
  pack4 true  true  = fsuc (fsuc (fsuc fzero))

  unpackL : Fin 4 → Bool
  unpackL fzero                      = false
  unpackL (fsuc fzero)               = false
  unpackL (fsuc (fsuc fzero))        = true
  unpackL (fsuc (fsuc (fsuc fzero))) = true

  unpackR : Fin 4 → Bool
  unpackR fzero                      = false
  unpackR (fsuc fzero)               = true
  unpackR (fsuc (fsuc fzero))        = false
  unpackR (fsuc (fsuc (fsuc fzero))) = true

  unpackL-pack4 : ∀ a b → unpackL (pack4 a b) ≡ a
  unpackL-pack4 false false = refl
  unpackL-pack4 false true  = refl
  unpackL-pack4 true  false = refl
  unpackL-pack4 true  true  = refl

  unpackR-pack4 : ∀ a b → unpackR (pack4 a b) ≡ b
  unpackR-pack4 false false = refl
  unpackR-pack4 false true  = refl
  unpackR-pack4 true  false = refl
  unpackR-pack4 true  true  = refl

  check4 : Fin 4 → Seal → Bool
  check4 c (seal t u _) = and (b-eq t (unpackL c)) (b-eq u (unpackR c))

  seal-eq : ∀ {t1 u1 f1 t2 u2 f2} →
    t1 ≡ t2 → u1 ≡ u2 → f1 ≡ f2 →
    seal t1 u1 f1 ≡ seal t2 u2 f2
  seal-eq refl refl refl = refl

fin4-local-self-contained : LocalSelfContained (Fin 4)
fin4-local-self-contained = record
  { repr     = λ s → pack4 (head (log s)) (head (cursor s))
  ; check    = check4
  ; sound    = sound4
  ; complete = comp4
  }
  where
  sound4 : ∀ s a → check4 (pack4 (head (log s)) (head (cursor s))) a ≡ true → Allowed s a
  sound4 (state h c) (seal t u f) ok =
    seal-eq
      (trans (b-eq-sound t (unpackL (pack4 (head h) (head c))) (and-l _ _ ok))
             (unpackL-pack4 (head h) (head c)))
      (trans (b-eq-sound u (unpackR (pack4 (head h) (head c))) (and-r _ _ ok))
             (unpackR-pack4 (head h) (head c)))
      refl

  comp4 : ∀ s a → Allowed s a → check4 (pack4 (head (log s)) (head (cursor s))) a ≡ true
  comp4 (state h c) a ok
    rewrite ok
          | unpackL-pack4 (head h) (head c)
          | unpackR-pack4 (head h) (head c)
          | b-eq-refl (head h)
          | b-eq-refl (head c)
    = refl

-- Theorem B2 (Continuation Self-Containment Kills EVERY Fixed Finite Carrier Fin k):
-- Requiring the internal carrier to represent the full future admissibility
-- predicate `Legal (load h) : List Seal → Bool` on reachable histories destroys
-- NOT ONLY FlatTypes (size ≤ 2) and Fin 4, but EVERY fixed finite carrier `Fin k`
-- for ANY k : Nat!
record ContinuationSelfContained (C : Set) : Set where
  field
    repr     : Word → C
    check    : C → List Seal → Bool
    sound    : ∀ h xs → check (repr h) xs ≡ true → Legal (load h) xs
    complete : ∀ h xs → Legal (load h) xs → check (repr h) xs ≡ true

no-fixed-carrier-continuation-self-containment :
  ∀ (k : Nat) → ¬ ContinuationSelfContained (Fin k)
no-fixed-carrier-continuation-self-containment k sc =
  C.no-fixed k repr faithful
  where
  open ContinuationSelfContained sc
  faithful : C.Faithful k repr
  faithful {h} {g} _ _ eq future leg =
    sound g future
      (subst (λ c → check c future ≡ true) eq (complete h future leg))

-- Adversarial Control B2 (The Inductive-Product Loophole):
-- Storing the full history as an unbounded inductive list `Word = List Bool`
-- DOES satisfy full ContinuationSelfContained with zero postulates!
-- Thus Continuation Self-Containment kills every fixed finite table Fin k
-- and forces unboundedly growing representations (≥ 2^n states at depth n),
-- while still admitting classical inductive data (`List Bool`) at O(n) cost
-- without by itself forcing higher-order Π-types or complex amplitudes.
private
  check-list : State → List Seal → Bool
  check-list _ [] = true
  check-list s (a ∷ as) =
    and (and (b-eq (tip a) (head (log s))) (b-eq (audit a) (head (cursor s))))
        (check-list (push s (fresh a)) as)

  check-list-sound : ∀ s xs → check-list s xs ≡ true → Legal s xs
  check-list-sound _ [] _ = tt
  check-list-sound (state h c) (seal t u f ∷ as) ok =
    let p1 = and-l (and (b-eq t (head h)) (b-eq u (head c))) (check-list (push (state h c) f) as) ok
        p2 = and-r (and (b-eq t (head h)) (b-eq u (head c))) (check-list (push (state h c) f) as) ok
    in seal-eq (b-eq-sound t (head h) (and-l (b-eq t (head h)) (b-eq u (head c)) p1))
               (b-eq-sound u (head c) (and-r (b-eq t (head h)) (b-eq u (head c)) p1))
               refl ,
       check-list-sound (push (state h c) f) as p2

  check-list-complete : ∀ s xs → Legal s xs → check-list s xs ≡ true
  check-list-complete _ [] _ = refl
  check-list-complete (state h c) (a ∷ as) (ok , rest)
    rewrite ok | b-eq-refl (head h) | b-eq-refl (head c) =
    check-list-complete (push (state h c) (fresh a)) as rest

word-continuation-self-contained : ContinuationSelfContained Word
word-continuation-self-contained = record
  { repr     = λ h → h
  ; check    = λ h xs → check-list (load h) xs
  ; sound    = λ h xs ok → check-list-sound (load h) xs ok
  ; complete = λ h xs leg → check-list-complete (load h) xs leg
  }

------------------------------------------------------------------------
-- PROBE C: Combined Two-Site Concurrent Self-Containment (4^n Scaling)
------------------------------------------------------------------------

-- When two concurrent sites each run a FlatHistory of depth n and their
-- joint future admissibility (Legal (load h1) xs1 × Legal (load h2) xs2)
-- must be represented inside a single finite carrier Fin k, the carrier
-- size must satisfy 2^(2n) = 4^n ≤ k.
record TwoSiteSelfContained (C : Set) : Set where
  field
    repr     : Word → Word → C
    check    : C → List Seal → List Seal → Bool
    sound    : ∀ h1 h2 xs1 xs2 →
               check (repr h1 h2) xs1 xs2 ≡ true →
               Legal (load h1) xs1 × Legal (load h2) xs2
    complete : ∀ h1 h2 xs1 xs2 →
               Legal (load h1) xs1 × Legal (load h2) xs2 →
               check (repr h1 h2) xs1 xs2 ≡ true

private
  split-take : Nat → Word → Word
  split-take zero    _        = []
  split-take (suc n) []       = []
  split-take (suc n) (b ∷ bs) = b ∷ split-take n bs

  split-drop : Nat → Word → Word
  split-drop zero    bs       = bs
  split-drop (suc n) []       = []
  split-drop (suc n) (_ ∷ bs) = split-drop n bs

  append : Word → Word → Word
  append []       ys = ys
  append (x ∷ xs) ys = x ∷ append xs ys

  split-size-take : ∀ m p bs → size bs ≡ m + p → size (split-take m bs) ≡ m
  split-size-take zero    _ _        _  = refl
  split-size-take (suc m) p (b ∷ bs) eq = cong suc (split-size-take m p bs (suc-inj eq))
    where
    suc-inj : ∀ {a b} → suc a ≡ suc b → a ≡ b
    suc-inj refl = refl

  split-size-drop : ∀ m p bs → size bs ≡ m + p → size (split-drop m bs) ≡ p
  split-size-drop zero    _ bs       eq = eq
  split-size-drop (suc m) p (_ ∷ bs) eq = split-size-drop m p bs (suc-inj eq)
    where
    suc-inj : ∀ {a b} → suc a ≡ suc b → a ≡ b
    suc-inj refl = refl

  split-rejoin : ∀ m p bs → size bs ≡ m + p →
                 append (split-take m bs) (split-drop m bs) ≡ bs
  split-rejoin zero    _ bs       _  = refl
  split-rejoin (suc m) p (b ∷ bs) eq = cong (b ∷_) (split-rejoin m p bs (suc-inj eq))
    where
    suc-inj : ∀ {a b} → suc a ≡ suc b → a ≡ b
    suc-inj refl = refl

  open import Wall1.FlatResidual using (reflection; scan; window; fits)

two-site-capacity-square : ∀ (n k : Nat) → TwoSiteSelfContained (Fin k) →
  C.power (n + n) ≤ k
two-site-capacity-square n k sc = fin-inj-le encodePair inj
  where
  open TwoSiteSelfContained sc
  encodePair : Fin (C.power (n + n)) → Fin k
  encodePair i =
    let w = C.decode (n + n) i
    in repr (split-take n w) (split-drop n w)

  sepL : ∀ {h1 h2 g1 g2} →
    size h1 ≡ n → size g1 ≡ n → repr h1 h2 ≡ repr g1 g2 → h1 ≡ g1
  sepL {h1} {h2} {g1} {g2} p1 q1 eq =
    reflection (trans p1 (sym q1))
      (_×_.proj₁ (sound g1 g2 (scan (load h1) (window h1)) []
        (subst (λ c → check c (scan (load h1) (window h1)) [] ≡ true) eq
               (complete h1 h2 (scan (load h1) (window h1)) [] (fits _ _ , tt)))))

  sepR : ∀ {h1 h2 g1 g2} →
    size h2 ≡ n → size g2 ≡ n → repr h1 h2 ≡ repr g1 g2 → h2 ≡ g2
  sepR {h1} {h2} {g1} {g2} p2 q2 eq =
    reflection (trans p2 (sym q2))
      (_×_.proj₂ (sound g1 g2 [] (scan (load h2) (window h2))
        (subst (λ c → check c [] (scan (load h2) (window h2)) ≡ true) eq
               (complete h1 h2 [] (scan (load h2) (window h2)) (tt , fits _ _)))))

  inj : Injective encodePair
  inj {i} {j} eq =
    let wi  = C.decode (n + n) i
        wj  = C.decode (n + n) j
        li  = C.length (n + n) i
        lj  = C.length (n + n) j
        eqL = sepL (split-size-take n n wi li) (split-size-take n n wj lj) eq
        eqR = sepR (split-size-drop n n wi li) (split-size-drop n n wj lj) eq
        eqW : wi ≡ wj
        eqW = trans (sym (split-rejoin n n wi li))
                (trans (cong (λ a → append a (split-drop n wi)) eqL)
                  (trans (cong (append (split-take n wj)) eqR)
                         (split-rejoin n n wj lj)))
    in trans (sym (C.round (n + n) i)) (trans (cong (C.encode (n + n)) eqW) (C.round (n + n) j))

-- Corollary: Every fixed finite carrier Fin k is refuted by two-site
-- concurrent self-containment at depth k (in fact even at half-depth, since 2^(2n) ≥ 2^n > n).
no-fixed-two-site-self-containment : ∀ (k : Nat) → ¬ TwoSiteSelfContained (Fin k)
no-fixed-two-site-self-containment k sc =
  absurd (≤-trans (C.above k) (≤-trans (pow-mono (k≤k+k k)) (two-site-capacity-square k k sc)))
  where
  absurd : ∀ {m} → suc m ≤ m → ⊥
  absurd (s≤s p) = absurd p

  suc-le : ∀ z → z ≤ suc z
  suc-le zero    = z≤n
  suc-le (suc z) = s≤s (suc-le z)

  add-suc-le : ∀ a b → a + b ≤ a + suc b
  add-suc-le zero    b = suc-le b
  add-suc-le (suc a) b = s≤s (add-suc-le a b)

  k≤k+k : ∀ m → m ≤ m + m
  k≤k+k zero = z≤n
  k≤k+k (suc m) = s≤s (≤-trans (k≤k+k m) (add-suc-le m m))

  add-mono : ∀ {a b c d} → a ≤ b → c ≤ d → a + c ≤ b + d
  add-mono z≤n     q = ≤-trans q (le-add-l _ _)
    where
    le-add-l : ∀ x y → y ≤ x + y
    le-add-l zero    _ = ≤-refl
    le-add-l (suc x) y = ≤-trans (le-add-l x y) (suc-le _)
  add-mono (s≤s p) q = s≤s (add-mono p q)

  pow-mono : ∀ {a b} → a ≤ b → C.power a ≤ C.power b
  pow-mono {a = zero}  {b = zero}  z≤n = ≤-refl
  pow-mono {a = zero}  {b = suc b} z≤n = ≤-trans (pow-mono {a = zero} {b = b} z≤n) (k≤k+k (C.power b))
  pow-mono (s≤s p) = add-mono (pow-mono p) (pow-mono p)

