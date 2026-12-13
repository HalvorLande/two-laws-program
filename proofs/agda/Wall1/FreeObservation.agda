{-# OPTIONS --safe --without-K #-}

module Wall1.FreeObservation where

-- What is forced by receiving an interpretation from a common free
-- realization? Use a small interface of commands and fixed observations.
-- The existence of the interpretations is an input, not an initiality
-- theorem for a particular kernel.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.SelfContainmentGenerativity using (⊥; ⊤; tt; ¬_; cong; sym; trans)
open import LawV2.ContextualInternalizationAndCensus using (HistoryWeakening)
open import LawV2.WeakeningMarginalProvenance using (JG4WeakeningStep)
open import LawV2.CapabilityCarrierAndQuotient using (CapNormalForm)

-- X may differ from model to model. The vocabulary and exposed
-- answers are fixed. A public refusal can be an explicit answer.
module Interface (Command Test Answer : Set) where
  record Model : Set₁ where
    constructor model
    field
      X : Set
      point : X
      step : Command → X → X
      read : Test → X → Answer
  open Model

  record Interpretation (F M : Model) : Set where
    constructor interpretation
    field
      map : X F → X M
      root : map (point F) ≡ point M
      action : (c : Command) (s : X F) → map (step F c s) ≡ step M c (map s)
      observable : (q : Test) (s : X F) → read M q (map s) ≡ read F q s
  open Interpretation

  -- A terminating old client can choose the next instruction based
  -- on any answer already obtained. There is no private query port.
  data Client : Set where
    return-value : Answer → Client
    perform : Command → Client → Client
    ask : Test → (Answer → Client) → Client

  run : (M : Model) → Client → X M → Answer
  run M (return-value a) s = a
  run M (perform c k) s = run M k (step M c s)
  run M (ask q k) s = run M (k (read M q s)) s

  preserve : {F M : Model} (e : Interpretation F M) (k : Client) (s : X F) →
             run M k (map e s) ≡ run F k s
  preserve e (return-value a) s = refl
  preserve {F} {M} e (perform c k) s =
    trans (cong (run M k) (sym (action e c s))) (preserve e k (step F c s))
  preserve {F} {M} e (ask q k) s =
    trans (cong (λ a → run M (k a) (map e s)) (observable e q s))
          (preserve e (k (read F q s)) s)

  agree : {F M : Model} → Interpretation F M → (k : Client) →
          run M k (point M) ≡ run F k (point F)
  agree {M = M} e k = trans (cong (run M k) (sym (root e))) (preserve e k _)

  -- Initiality gives both maps. Uniqueness is unnecessary for this
  -- direction. M and N need not amalgamate over the new private facts.
  common : {F M N : Model} → Interpretation F M → Interpretation F N →
           (k : Client) → run M k (point M) ≡ run N k (point N)
  common m n k = trans (agree m k) (sym (agree n k))

  -- Sharpness. A comparison preserving every client on every
  -- inherited state must preserve each primitive exposed observation.
  tests-necessary : (F M : Model) (f : X F → X M) →
    ((k : Client) (s : X F) → run M k (f s) ≡ run F k s) →
    (q : Test) (s : X F) → read M q (f s) ≡ read F q s
  tests-necessary F M f h q s = h (ask q return-value) s

-- An opaque point freely generated among pointed sets. Every pointed
-- target receives a unique map on values. Its point can still have
-- either Boolean spelling in privately interpreted coordinates.
module Point where
  extend : {X : Set} → X → ⊤ → X
  extend x tt = x

  only : {X : Set} (x : X) (f : ⊤ → X) → f tt ≡ x → (u : ⊤) → f u ≡ extend x u
  only x f p tt = p

  no-fixed-reading : (r : ⊤ → Bool) →
    ((x : Bool) → extend x tt ≡ r tt) → ⊥
  no-fixed-reading r h = different (trans (h false) (sym (h true)))
    where
    different : ¬ (false ≡ true)
    different ()

-- The repository's two actual weakening records supply different
-- hypotheses. These lemmas state the precise additional readout needed.
module Provenance (W : JG4WeakeningStep) where
  open JG4WeakeningStep W

  -- Fixed observation of the shared canonical key, including the
  -- equation provenance. No assumption that every output is such a test.
  same-key-test : {O : Set} (read : CapNormalForm scheme → O) (g : RawBefore) →
    read (decodeAfter (wk-raw g)) ≡ read (decodeBefore g)
  same-key-test read g = cong read (wk-raw-nf g)

  -- If the test can change, even taking exactly the same argument
  -- cannot force the test results to agree.
  changing-test : (g : RawBefore) →
    Σ (CapNormalForm scheme → Bool) (λ old →
    Σ (CapNormalForm scheme → Bool) (λ new →
      ¬ (old (decodeBefore g) ≡ new (decodeAfter (wk-raw g)))))
  changing-test g = (λ _ → false) , (λ _ → true) , (λ ())

-- Derivability, with the precise query p fixed, survives. If a
-- derivation is a reusable delivery license, its interpretation
-- yields the promised answer. This last bridge is not a field of W.
module Fact {Pair : Set} (W : HistoryWeakening Pair) (p : Pair) where
  open HistoryWeakening W

  repeatable : {O : Set} (value : O) (execute : DerivAfter p → O) →
    ((d : DerivAfter p) → execute d ≡ value) →
    (d : DerivBefore p) → Σ (DerivAfter p) (λ e → execute e ≡ value)
  repeatable value execute verify d =
    deriv-monotone p d , verify (deriv-monotone p d)
