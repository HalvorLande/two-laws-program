{-# OPTIONS --safe --without-K #-}

module SelectionDepth.HistoryRepresentation where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Sigma using (Σ; _,_)

-- Branching is allowed. Each public label identifies at most one
-- successor at a state. A state with no successors is permitted.
-- The mark records a finite execution so far, possibly empty.

private
  variable
    A B : Set

  sym : {x y : A} → x ≡ y → y ≡ x
  sym refl = refl

  trans : {x y z : A} → x ≡ y → y ≡ z → x ≡ z
  trans refl q = q

  cong : (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
  cong f refl = refl

  infixr 5 _++_
  _++_ : List A → List A → List A
  [] ++ v = v
  (x ∷ u) ++ v = x ∷ (u ++ v)

  snoc : (u : List A) (x : A) (v : List A) →
         (u ++ (x ∷ [])) ++ v ≡ u ++ (x ∷ v)
  snoc [] x v = refl
  snoc (y ∷ u) x v = cong (y ∷_) (snoc u x v)

  data Empty : Set where

  false≠true : false ≡ true → Empty
  false≠true ()

  out : Empty → A
  out ()

record System (Label : Set) : Set₁ where
  constructor system
  field
    State : Set
    root : State
    step : State → Label → Maybe State

  run : State → List Label → Maybe State
  run s [] = just s
  run s (x ∷ u) with step s x
  ... | nothing = nothing
  ... | just t = run t u

  can : State → List Label → Bool
  can s [] = true
  can s (x ∷ u) with step s x
  ... | nothing = false
  ... | just t = can t u

  closed : (s : State) (u v : List Label) →
           can s (u ++ v) ≡ true → can s u ≡ true
  closed s [] v _ = refl
  closed s (x ∷ u) v p with step s x
  ... | nothing = p
  ... | just t = closed t u v p

  reached : (s : State) (u : List Label) → can s u ≡ true →
            Σ State (λ t → run s u ≡ just t)
  reached s [] _ = s , refl
  reached s (x ∷ u) p with step s x
  ... | nothing = out (false≠true p)
  ... | just t = reached t u p

  -- Every continuation test at a reached state can be answered at
  -- the root by prefixing the labels used to get there.
  residual : (s : State) (u v : List Label) {t : State} →
             run s u ≡ just t → can t v ≡ can s (u ++ v)
  residual s [] v refl = refl
  residual s (x ∷ u) v p with step s x
  ... | nothing = out (no-arrival p)
    where
    no-arrival : {t : State} → nothing ≡ just t → Empty
    no-arrival ()
  ... | just t = residual t u v p

open System

record World (Label : Set) : Set₁ where
  constructor world
  field
    model : System Label
    actual : List Label
    valid : can model (root model) actual ≡ true

open World

-- The target contains no states, transition function or state names.
-- Its language is decidable, contains ε and is closed under prefixes.
record Description (Label : Set) : Set where
  constructor marked
  field
    allows : List Label → Bool
    initial : allows [] ≡ true
    prefix : (u v : List Label) → allows (u ++ v) ≡ true → allows u ≡ true
    mark : List Label
    member : allows mark ≡ true

open Description

describe : World A → Description A
describe (world M h p) =
  marked (can M (root M)) refl (closed M (root M)) h p

-- Construct a system from the description alone. States outside
-- the language are unreachable from the root.
module Rebuild {Label : Set} (d : Description Label) where
  Word = List Label
  L = allows d

  next : Word → Label → Maybe Word
  next u x with L (u ++ (x ∷ []))
  ... | true = just (u ++ (x ∷ []))
  ... | false = nothing

  tree : System Label
  tree = system Word [] next

  missing : (u v : Word) → L u ≡ false → L (u ++ v) ≡ false
  missing u v q with L (u ++ v) in p
  ... | false = refl
  ... | true = out (false≠true (trans (sym q) (prefix d u v p)))

  recover : (u v : Word) → L u ≡ true → can tree u v ≡ L (u ++ v)
  recover u [] p = sym (trans (cong L (append-empty u)) p)
    where
    append-empty : (w : Word) → w ++ [] ≡ w
    append-empty [] = refl
    append-empty (x ∷ w) = cong (x ∷_) (append-empty w)
  recover u (x ∷ v) p with L (u ++ (x ∷ [])) in q
  ... | true = trans (recover (u ++ (x ∷ [])) v q) (cong L (snoc u x v))
  ... | false = trans (sym (missing (u ++ (x ∷ [])) v q)) (cong L (snoc u x v))

  realise : World Label
  realise = world tree (mark d) (trans (recover [] (mark d) (initial d)) (member d))

open Rebuild using (realise)

-- Use pointwise agreement to avoid any axiom of function equality
-- or uniqueness of proofs about the marks.
record Agree {Label : Set} (d e : Description Label) : Set where
  constructor agree
  field
    same-tests : (u : List Label) → allows d u ≡ allows e u
    same-mark : mark d ≡ mark e

open Agree

roundtrip : (d : Description A) → Agree (describe (realise d)) d
roundtrip d = agree (λ u → Rebuild.recover d [] u (initial d)) refl

equivalent : World A → World A → Set
equivalent w z = Agree (describe w) (describe z)

-- Observers need only ask whether u occurred as an initial segment,
-- for arbitrary finite u. Mutual prefix inclusion forces equal marks.
infix 4 _⊑_
data _⊑_ {Label : Set} : List Label → List Label → Set where
  empty : ∀ {v} → [] ⊑ v
  keep : ∀ {x u v} → u ⊑ v → (x ∷ u) ⊑ (x ∷ v)

itself : (u : List A) → u ⊑ u
itself [] = empty
itself (x ∷ u) = keep (itself u)

tails : {x y : A} {u v : List A} → (x ∷ u) ⊑ (y ∷ v) → u ⊑ v
tails (keep p) = p

antisymmetric : {u v : List A} → u ⊑ v → v ⊑ u → u ≡ v
antisymmetric empty empty = refl
antisymmetric (keep {x} p) q = cong (x ∷_) (antisymmetric p (tails q))

from-tests : (w z : World A) →
             (∀ u → allows (describe w) u ≡ allows (describe z) u) →
             (∀ u → u ⊑ actual w → u ⊑ actual z) →
             (∀ u → u ⊑ actual z → u ⊑ actual w) →
             equivalent w z
from-tests w z checks forward backward =
  agree checks (antisymmetric (forward _ (itself _)) (backward _ (itself _)))

to-prefix : (w z : World A) → equivalent w z →
            ∀ u → u ⊑ actual w → u ⊑ actual z
to-prefix w z p u rewrite same-mark p = λ r → r

adequate : (w : World A) → equivalent (realise (describe w)) w
adequate w = roundtrip (describe w)

-- Any observation constant on equivalent systems factors through the
-- description. The representative is unique among extensional functions.
module Factor {Label Answer : Set}
              (observe : World Label → Answer)
              (invariant : ∀ w z → equivalent w z → observe w ≡ observe z) where
  read : Description Label → Answer
  read d = observe (realise d)

  extensional : ∀ d e → Agree d e → read d ≡ read e
  extensional d e p = invariant (realise d) (realise e)
    (agree (λ u → trans (same-tests (roundtrip d) u)
                    (trans (same-tests p u) (sym (same-tests (roundtrip e) u))))
           (same-mark p))

  factor : ∀ w → read (describe w) ≡ observe w
  factor w = invariant (realise (describe w)) w (adequate w)

  unique : (g : Description Label → Answer) →
           (∀ d e → Agree d e → g d ≡ g e) →
           (∀ w → g (describe w) ≡ observe w) →
           ∀ d → g d ≡ read d
  unique g respects factors d =
    trans (sym (respects _ d (roundtrip d))) (factors (realise d))

-- No compression preserving all the tests and the mark can identify
-- descriptions that disagree. This does not put a bound on the number
-- of symbols or data structures used to store the two components.
minimal : {Code : Set} (encode : World A → Code)
          (test : Code → List A → Bool) (history : Code → List A) →
          (∀ w u → test (encode w) u ≡ allows (describe w) u) →
          (∀ w → history (encode w) ≡ actual w) →
          ∀ w z → encode w ≡ encode z → equivalent w z
minimal encode test history answers records w z p =
  agree (λ u → trans (sym (answers w u))
                 (trans (cong (λ c → test c u) p) (answers z u)))
        (trans (sym (records w)) (trans (cong history p) (records z)))

-- One empty register can take either of two labels, or only false.
-- After one entry both systems stop. Swapping only the mark, or only
-- the alternatives, gives counterexamples to each proposed omission.
module Register where
  both only-false : System Bool
  both = system Bool false λ where
    false x → just true
    true  x → nothing
  only-false = system Bool false λ where
    false false → just true
    _ _ → nothing

  left right restricted : World Bool
  left = world both (false ∷ []) refl
  right = world both (true ∷ []) refl
  restricted = world only-false (false ∷ []) refl

  no-mark-from-language :
    (pick : (List Bool → Bool) → List Bool) →
    (∀ w → pick (allows (describe w)) ≡ actual w) → Empty
  no-mark-from-language pick law = different (trans (sym (law left)) (law right))
    where
    different : (false ∷ []) ≡ (true ∷ []) → Empty
    different ()

  no-language-from-mark :
    (infer : List Bool → List Bool → Bool) →
    (∀ w u → infer (actual w) u ≡ allows (describe w) u) → Empty
  no-language-from-mark infer law =
    false≠true (trans (sym (law restricted (true ∷ []))) (law left (true ∷ [])))
