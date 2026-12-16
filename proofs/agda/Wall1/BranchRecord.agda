{-# OPTIONS --safe --without-K #-}

-- Two independent tests for storage of a chosen branch. The first
-- compares the times at which the constructor equation is demanded.
-- The second restricts what an earlier record can store and how a
-- later reader can inspect it.
module Wall1.BranchRecord where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Nat using (zero)
open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Sigma using (fst)
open import Agda.Builtin.Unit using (⊤; tt)
open import LawV2.SelfContainmentGenerativity using
  (¬_; _⊎_; inl; inr; cong; trans; z≤n; s≤s)
open import Wall1.OpenNormalization using
  (Term; star; z; R; _≈_; back; join; identical; same; close; identity; unchanged)
open import Wall1.DirectedEvidence using (cast; then-do; reindex)
open import Wall1.ObservedProgram using (run; naturality)
open import Wall1.UnitFactors using (eye)
open import Wall1.BranchWords using (Word; write; faithful; answer; fit)
open import Wall1.BranchPivot using (slots)
open import Wall1.BranchSelectors using (price-map)
import Wall1.BranchPlan as Plan
import Wall1.OpenSection as O
import Wall1.UseSection as S
import Wall1.TerminalRecovery as T
import Wall1.PointSyntax as P
import Wall1.SuffixSyntax as D
import Wall1.TerminalEvidence as E

private variable
  I X F : Set

Constant : (I → Word) → Set
Constant {I} w = (i j : I) → w i ≡ w j

-- Use the exact Realization interface of BranchPlan.Menu. In particular
-- the two late arguments need only be convertible to the fresh variable.
module Timing (I : Set) (w : I → Word) where
  module M = Plan.Menu I w
  open M using (Realization)
  open Realization

  forced : (r : Realization) → O.Compute (program r) → Constant w
  forced r e i j = faithful (join (back (exact-at r i))
    (join (O.factor (program r) e (input r i))
    (join (T.plug (run (O.section (program r)) star)
                  (join (fresh r i) (back (fresh r j))))
    (join (back (O.factor (program r) e (input r j))) (exact-at r j)))))

  obstruction : {i j : I} → ¬ (w i ≡ w j) →
                (r : Realization) → ¬ O.Compute (program r)
  obstruction {i} {j} apart r e = apart (forced r e i j)

  -- There is an explicit failing test. Put the section argument at the
  -- point and interpret every opaque auxiliary symbol by a fresh neutral.
  failed-probe : {i j : I} → ¬ (w i ≡ w j) →
                 (r : Realization) → ¬ (answer (program r) O.probe ≈ star)
  failed-probe {i} {j} apart r e =
    obstruction {i} {j} apart r (O.detect (program r) e)

  -- Once the assignment has been made the terminal section computes
  -- even for the original opaque predicate and its arbitrary method.
  select : Realization → I → S.Section
  select r i = then-do (reindex (input r i) (program r)) (cast (fresh r i))

  selected : (r : Realization) (i : I) → run (select r i) star ≈ write (w i)
  selected r i = exact-at r i

  computes : (r : Realization) (i : I) →
             fst (E.build (reindex close (select r i))) D.≃ D.arg tt
  computes r i = S.compute (select r i)

  -- Conversely, in a nonempty realizable constant menu one may freeze a
  -- single assignment. The resulting program has no opaque operations.
  module Freeze (r : Realization) (i : I) (agreement : Constant w) where
    h = select r i

    single : Realization
    single = record
      { arity = zero ; program = h ; input = λ _ → identity
      ; fresh = λ _ → same
      ; exact-at = λ j → join (identical
          (trans (naturality identity h star) (unchanged (run h star))))
          (join (selected r i) (identical (cong write (agreement i j)))) }

    unchanged-cost : slots (program single) ≡ slots (program r)
    unchanged-cost = price-map (input r i) (program r)

    early : O.Compute (program single)
    early = O.sufficient h (clear (run h star))
      where
      clear : (t : Term zero) → O.NoAsk t
      clear star = O.pt
      clear z = O.arg
      clear (R a b) = O.node (clear a) (clear b)

-- X names the old Unit variables, F the fields of a record, of arbitrary
-- cardinality. Fields can be arbitrary old terms. The fixed reader sees
-- the old variables, every field and the later argument. It may use rec
-- freely. It cannot inspect raw syntax or distinguish convertible fields.
module Ground (X F : Set) where
  Record = F → P.Tm X
  Reader = D.Motive (X ⊎ F)

  fill : Record → X ⊎ F → P.Tm X
  fill fields (inl x) = P.v x
  fill fields (inr f) = fields f

  read : Reader → Record → D.Motive X
  read t fields = P.plug (D.lift (fill fields)) t

  -- The test preserves the late variable while setting all old inputs
  -- to the point. It is weaker than demanding all later substitutions.
  pin : ∀ {V} → D.More V → P.Tm ⊤
  pin D.here = P.v tt
  pin (D.old _) = P.pt

  erase : (u : P.Tm X) → P.plug pin (D.wk u) P.≈ P.pt
  erase (P.v _) = P.same
  erase P.pt = P.same
  erase (P.rec b x) = P.chain (P.both (erase b) (erase x)) (P.beta P.pt)

  collapse : (t : Reader) (fields : Record) →
             P.plug pin (read t fields) P.≈ P.plug pin t
  collapse t fields rewrite P.compose (D.lift (fill fields)) pin t =
    P.respect eq t
    where
    eq : ∀ u → P.plug pin (D.lift (fill fields) u) P.≈ pin u
    eq D.here = P.same
    eq (D.old u) = erase (fill fields u)

  record Service (w : I → Word) : Set where
    field
      store : I → Record
      reader : Reader
      exact : ∀ i → P.plug pin (read reader (store i)) P.≈ E.index (write (w i))

  constant : {w : I → Word} → Service w → Constant w
  constant s i j = faithful (join (back (identical (E.back-index _)))
    (join (E.reflect (P.chain (P.flip (exact i))
      (P.chain (collapse reader (store i))
        (P.chain (P.flip (collapse reader (store j))) (exact j)))))
      (identical (E.back-index _))))
    where open Service s

  obstruction : {w : I → Word} {i j : I} →
                ¬ (w i ≡ w j) → ¬ Service w
  obstruction {i = i} {j} apart s = apart (constant s i j)

  -- Sharp for a nonempty menu. With only one observable word, the
  -- fixed reader can write it directly and ignore every earlier field.
  private
    literal : T.U → Reader
    literal star = P.pt
    literal z = P.v D.here
    literal (R a b) = P.rec (literal a) (literal b)

    applies : (t : T.U) → P.plug pin (literal t) P.≈ E.index t
    applies star = P.same
    applies z = P.same
    applies (R a b) = P.both (applies a) (applies b)

  fixed : {w : I → Word} → I → Constant w → Service w
  fixed {w = w} i eq = record
    { store = λ _ _ → P.pt
    ; reader = literal (write (w i))
    ; exact = λ j → P.chain (collapse (literal (write (w i))) (λ _ → P.pt))
        (P.chain (applies (write (w i))) (E.preserve (identical (cong write (eq i j))))) }

-- At constant Unit with point method, a(z) is R(*,z) and b(z) is
-- R(R(*,z),z). The very same two words witness both obstructions.
module Pair where
  words : Bool → Word
  words false = eye ∷ []
  words true = eye ∷ eye ∷ []

  apart : ¬ (words false ≡ words true)
  apart ()

  module M = Plan.Menu Bool words
  module A = Timing Bool words

  plan : M.Layout
  plan = M.layout 0 1 λ where
    false → fit [] [] z≤n z≤n refl
    true → fit [] (eye ∷ []) z≤n (s≤s z≤n) refl

  example : M.Realization
  example = M.compile plan

  late : ∀ i → fst (E.build (reindex close (A.select example i))) D.≃ D.arg tt
  late = A.computes example

  too-early : ¬ O.Compute (M.Realization.program example)
  too-early = A.obstruction {false} {true} apart example

  no-ground : ¬ Ground.Service X F words
  no-ground {X} {F} = Ground.obstruction X F {w = words} {false} {true} apart
