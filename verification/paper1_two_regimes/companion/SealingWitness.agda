{-# OPTIONS --safe --cubical --guardedness #-}

module SealingWitness where

open import Cubical.Foundations.Prelude
open import Core.Nat using (ℕ; zero; suc; _+_)
import Semantics.CubicalFoundation as F
import Semantics.SealedExtension as S
import Metatheory.FiniteInterfaceBasis as Basis
import Metatheory.GlobalActionSemantics as Action
import Metatheory.ActiveBasisContract as Contract
import Metatheory.UpperBound as U
import Metatheory.KanSubsumption as K
import CubicalOpenBox.Base as O
import CubicalOpenBox.Extension as E
import CubicalOpenBox.Contractible as C
import CubicalOpenBox.Substitution as R

-- Use the archived types directly, including their own natural numbers.
-- The binary result is an observation, not a new sealed code.
data Bit : Type₀ where lo hi : Bit
data Empty : Type₀ where
data One : Type₀ where unit : One

reject : lo ≡ hi → Empty
reject p = subst T p unit
  where
  T : Bit → Type₀
  T lo = One
  T hi = Empty

-- An actual fixed-boundary theorem for structural extensions of
-- arbitrary length. The readout need not be given as factoring
-- through the old boundary. We construct that factorization.
module Structural {A : Type₀} {φ : I} (u : I → Partial φ A)
                  (a : A [ φ ↦ u i0 ]) (n : ℕ) where
  Old = K.StructuralObligation u a 2
  New = K.StructuralObligation u a (2 + n)
  π = U.collapse-to-depth-two u a n
  lift-old = U.extend-from-depth-two u a n

  module Read {T : Type₀} (read : New → T) where
    descended : Old → T
    descended b = read (lift-old b)

    factors : (w : New) → descended (π w) ≡ read w
    factors w = cong read (U.extend-after-collapse u a n w)

    invariant : (w w' : New) → π w ≡ π w' → read w ≡ read w'
    invariant w w' p = sym (factors w) ∙ cong descended p ∙ factors w'

    unique : (r : Old → T) → ((w : New) → r (π w) ≡ read w) →
             (b : Old) → r b ≡ descended b
    unique r h b = cong r (sym (U.collapse-after-extend u a n b)) ∙ h (lift-old b)

    -- Pointwise calibration on one canonical extension is necessary
    -- and sufficient for agreement with a particular OLD computation.
    keep : (r : Old → T) → ((b : Old) → descended b ≡ r b) →
           (w : New) → read w ≡ r (π w)
    keep r test w = sym (factors w) ∙ test (π w)

-- A deterministic, covered basis site has a contractible action
-- type. Any private response with such a restriction gives the same
-- answer when read by the same public test.
module Site {B : Basis.ActiveInterface ℓ-zero}
            (X : Action.GlobalActionPayload B ℓ-zero) (total : Action.ActionTotality X)
            (i : Basis.InterfaceFieldOf B) where
  Answers = Action.actsOnField X i
  one : isContr Answers
  one = Contract.exactlyOneAction (Contract.active-basis-contract-entails-density
           (Contract.global-action-totality-implies-active-basis-contract total)) i

  same : {Y T : Type₀} (old : Answers) (restrict : Y → Answers)
         (read : Answers → T) (w : Y) → read (restrict w) ≡ read old
  same old restrict read w = cong read (sym (snd one (restrict w)) ∙ snd one old)

-- The following tests delimit precisely what the archived record types
-- can express. They do not change the stronger discipline in the paper.
module Sequence (foundation : F.SemanticCubicalFoundation ℓ-zero) where
  state : S.SemanticLibraryState foundation
  state = record { ActiveInterface = Bit }

  layer : Bit → S.SemanticSealedLayer foundation state
  layer b = record { Payload = One ; ResolvedTrace = Empty
                   ; interpretation = λ _ → b ; payloadSize = 1 ; traceSize = 0 }

  color : ℕ → Bit
  color zero = lo
  color (suc n) = hi

  series : S.SemanticSealedSequence foundation
  series = record { stateAt = λ _ → state
                  ; layerAt = λ n → layer (color n) }

  open import Cubical.Data.Sum.Base using (inl)

  probe : (n : ℕ) → Bit
  probe n = S.interpretation (S.layerAt series n) (inl unit)

  -- The layers even have identical public interface types. A proof
  -- that their fields reference the same earlier declaration is absent.
  unchanged : S.I_n (S.layerAt series zero) ≡ S.I_n (S.layerAt series 1)
  unchanged = refl

  unequal : probe zero ≡ probe 1 → Empty
  unequal = reject

module Reindex where
  -- reindexCenter gives a square for the TOTAL extension. The record
  -- also carries a map on lids. Does projection commute automatically?
  side : I → Partial i1 Bit
  side _ _ = lo

  base : Bit [ i1 ↦ side i0 ]
  base = inS lo

  box : O.OpenBox side base
  box = O.mkOpenBox

  center = E.canonicalOpenExt side base box

  witness : R.OpenBoxReindexing box box
  witness = record
    { reindexLid = λ _ → hi
    ; reindexOpenExt = λ e → e
    ; reindexCenter = refl
    ; reindexContraction = C.canonicalOpenExtContracts side base box }

  center-ok : R.reindexOpenExt witness center ≡ center
  center-ok = R.center-natural-under-reindexing witness

  missing-square : fst (R.reindexOpenExt witness center) ≡
                   R.reindexLid witness (fst center) → Empty
  missing-square = reject

  -- The commuting projection can be proved on one input instead
  -- of every extension because the source is contractible.
  module Repair (ρ : R.OpenBoxReindexing box box)
                (test : fst (R.reindexOpenExt ρ center) ≡ R.reindexLid ρ (fst center)) where
    all : (e : E.OpenExt side base box) →
          fst (R.reindexOpenExt ρ e) ≡ R.reindexLid ρ (fst e)
    all e = subst (λ t → fst (R.reindexOpenExt ρ t) ≡ R.reindexLid ρ (fst t))
                  (C.canonicalOpenExtContracts side base box e) test

-- What the pinned raw admissibility record checks about exports. This
-- is a theorem about the representation, not a semantic authorization
-- to export private definitions in the surface calculus.
import Metatheory.RawStructuralSyntax as Raw
import Metatheory.RawStructuralTyping as Check
import Metatheory.InterfaceCalculus as Lib

module Policy {ℓ : Level} {B : Lib.LibraryState ℓ} (e : Raw.RawExtension ℓ)
              (ok : Check.AdmissibleRawExtension B e) where
  open Check
  open Raw
  set : ExportPolicy → RawExtension ℓ
  set p = record e { exportPolicy = p }

  -- Reuse all three typing families, and exactly the same three types
  -- stored for sealing, opacity and policy soundness. These latter
  -- fields in this version are types, not proofs of indexed predicates.
  retain : ∀ p → AdmissibleRawExtension B (set p)
  retain p = mkAdmissibleRawExtension
    (mkPayloadWellTyped (payloadFieldTyped (payloadWellTyped ok)))
    (mkStructuralClausesWellTyped (structuralClauseTyped (structuralWellTyped ok)))
    (mkAlgebraicWellTyped (algebraicFieldTyped (algebraicWellTyped ok)))
    (mkSealingDerivation (payloadSealedWithTrace (sealingDerivation ok)))
    (mkOpacityRespected (hiddenPayloadNotExportedAsTrace (opacityRespected ok)))
    (mkExportPolicySound (exportsOnlySealedPayloadAndTrace (exportPolicySound ok)))

  vary : ExportDecision → ExportPolicy
  vary d = record (exportPolicy e) { algebraicExport = d }

  same-clauses : structural (set (vary hidden)) ≡ structural (set (vary exported))
  same-clauses = refl

  same-trace : traceExport (exportPolicy (set (vary hidden))) ≡
               traceExport (exportPolicy (set (vary exported)))
  same-trace = refl

  distinguish : ExportDecision → Bit
  distinguish hidden = lo
  distinguish exported = hi
  distinguish transparentAlias = lo

  different : algebraicExport (exportPolicy (set (vary hidden))) ≡
              algebraicExport (exportPolicy (set (vary exported))) → Empty
  different path = reject (cong distinguish path)

