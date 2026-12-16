{-# OPTIONS --safe --without-K #-}

module Wall1.FunIndexClosed where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Agda.Builtin.Nat using (Nat; _+_)
open import LawV2.GenericSubstitutionNaturality hiding (Fin)
open import LawV2.SelfContainmentGenerativity using (Fin; _≤_; fin-inj-le; Injective)
open import Wall1.TransportJoin using (_≈_; same; back; via; unique)
open import Wall1.TransportCongruence using (move; by-eq; to-normal)
open import Wall1.FunIndexClosedSyntax
open import Wall1.FunIndexClosedRelation using (Name; atom; P; module At) public
open import Wall1.FunIndexClosedSound using (module Interpret)
import Wall1.ConsumerSyntax as K

private variable
  I J V : Set
  n k : Nat

-- The index set I can be any set of distinct names. For the
-- paper's n local inputs and two constants take I = Fin (n + 2).
A : KTm (Name I)
A = k-app (k-var P) k-unit

label : I → KTm (Name I)
label i = k-var (atom i)

data Slot {I : Set} : Name I → KTm (Name I) → Set where
  available : ∀ {i} → Slot (atom i) A

prefix : Context (Name I)
prefix = ctx (k-var P) Slot

-- Interpret each input by its renamed coordinate. No injectivity
-- assumption is needed. In particular the names may be identified.
send : (I → J) → Sub (Name I) (Name J)
send f P = k-var P
send f (atom i) = label (f i)

environment : (f : I → J) → Interpret.Env J prefix (send f)
environment {J = J} f = Interpret.env (λ i _ → _ , At.fibre same)
  (λ { {atom i} available → _ , At.fibre same , f i , same })

identity : ∀ I → Interpret.Env I prefix id-sub
identity I = Interpret.env (λ i _ → _ , At.fibre same)
  (λ { {atom i} available → _ , At.fibre same , i , same })

module Answers (I : Set) where
  module R = At I
  module S = Interpret I
  private variable
    t u T : R.Tm

  real : Der prefix t T → R.Elem t T
  real {t} {T} h = R.convert (by-eq (subst-id t))
    (R.change (by-eq (subst-id T)) (S.sound h (identity I)))

  point-only : Der prefix t k-unit-ty → t ≈ k-unit
  point-only d = R.view (R.unit same) (real d)

  select : Der prefix t A → Σ I (λ i → t ≈ label i)
  select d = R.view (R.fibre same) (real d)

  -- These are actual finite reduction sequences in plus-compute,
  -- even if the derivation used both directions of conversion.
  point-steps : Der prefix t k-unit-ty → K.Steps K.plus-compute t k-unit
  point-steps h = to-normal (λ ()) (point-only h)

  origin : Der prefix t A → I
  origin h = fst (select h)

  result : (h : Der prefix t A) → t ≈ label (origin h)
  result h = snd (select h)

  steps : (h : Der prefix t A) → K.Steps K.plus-compute t (label (origin h))
  steps h = to-normal (λ ()) (result h)

  -- This equation holds for any later simultaneous substitution,
  -- including those adding a free index or replacing the family.
  later : (h : Der prefix t A) → (σ : Sub (Name I) V) →
          subst σ t ≈ σ (atom (origin h))
  later h σ = move σ (result h)

  separate : ∀ {i j : I} → label i ≈ label j → i ≡ j
  separate q with unique (λ ()) (λ ()) q
  ... | refl = refl

  necessary : (h : Der prefix t A) (d : Der prefix u A) →
              t ≈ u → origin h ≡ origin d
  necessary h d q = separate (via (back (result h)) (via q (result d)))

  sufficient : (h : Der prefix t A) (d : Der prefix u A) →
               origin h ≡ origin d → t ≈ u
  sufficient h d e = via (result h) (via (by-eq (cong label e)) (back (result d)))

  decode : (i : I) → Der prefix (label i) A
  decode i = var available

  onto : ∀ i → origin (decode i) ≡ i
  onto i = separate (back (result (decode i)))

  -- Even a proof-sensitive recorder must distinguish the inputs.
  -- Conversely origin attains this bound and is invariant.
  module Record {X : Set} (save : ∀ {t : R.Tm} → Der prefix t A → X) where
    canonical : I → X
    canonical i = save (decode i)

    Reflects = ∀ {t u : R.Tm} (h : Der prefix t A) (d : Der prefix u A) → save h ≡ save d → t ≈ u
    Invariant = ∀ {t u : R.Tm} (h : Der prefix t A) (d : Der prefix u A) → t ≈ u → save h ≡ save d

    injective : Reflects → Injective canonical
    injective ok {x} {y} e = separate (ok (decode x) (decode y) e)

    factors : Invariant → ∀ {t : R.Tm} (h : Der prefix t A) → save h ≡ canonical (origin h)
    factors h p = h p (decode (origin p)) (result p)

    forced : (f : I → X) → (∀ {t : R.Tm} (d : Der prefix t A) → save d ≡ f (origin d)) →
             ∀ i → canonical i ≡ f i
    forced f h i = trans (h (decode i)) (cong f (onto i))

module Count (n k : Nat)
  (save : ∀ {t : KTm (Name (Fin (n + 2)))} → Der prefix t A → Fin k) where
  open Answers.Record (Fin (n + 2)) save
  minimum : Reflects → n + 2 ≤ k
  minimum ok = fin-inj-le canonical (injective ok)
