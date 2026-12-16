{-# OPTIONS --safe --without-K #-}

-- Model of the raw Schema::transport constructor in CRP-1.  The source
-- is an equation schema (right = Some r), the output a typing schema
-- (right = None).  Telescope entries are appended on the right.
-- This concerns recoverability of syntax, independently of typing,
-- publication, compilation, and proof replay.
module Wall1.TransportAnchor where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Nat using (Nat; suc)
open import LawV2.SelfContainmentGenerativity using
  (_×_; _,_; ¬_; cong; sym; trans; subst; fzero)
import Wall1.OpenNormalization as U
import Wall1.ContextualReceipt as C
module V = C.Verification
import Wall1.ProbeBranch as B

-- Unbounded natural indices.  This records the constructors read by
-- the schema interpreter, not a model of a machine's resource limits.
data Expr : Set where
  sort local : Nat → Expr
  meta : Nat → List Expr → Expr
  unit-type point : Expr
  pi lam app sigma : Expr → Expr → Expr
  pair : Expr → Expr → Expr → Expr
  fst snd : Expr → Expr
  elim : Expr → Expr → Expr → Expr

data Decl : Set where
  decl : List Expr → Expr → Decl

infixl 5 _▻_
data Context : Set where
  empty : Context
  _▻_ : Context → Decl → Context

length : Context → Nat
length empty = 0
length (Γ ▻ _) = suc (length Γ)

data Equation : Set where
  equation : Context → Expr → Expr → Expr → Equation

data Goal : Set where
  typed : Context → Expr → Expr → Goal

transport : Equation → Goal
transport (equation Γ l r ty) =
  typed (Γ ▻ decl (ty ∷ []) (sort 0) ▻ decl [] (meta q (l ∷ [])))
        (meta (suc q) []) (meta q (r ∷ []))
  where q = length Γ

-- Partial extraction alone is NOT validation. Rebuilding the goal
-- below also checks the ignored slots and the evidence term.
extract : Goal → Maybe Equation
extract (typed (Γ ▻ decl (ty ∷ []) (sort 0) ▻ decl [] (meta _ (l ∷ [])))
               _ (meta _ (r ∷ []))) = just (equation Γ l r ty)
extract _ = nothing

split : ∀ e → extract (transport e) ≡ just e
split (equation _ _ _ _) = refl

-- A total retraction on raw syntax. The default is immaterial on
-- generated goals and conveys no evidence about malformed inputs.
recover : Goal → Equation
recover g with extract g
... | just e = e
... | nothing = equation empty point point unit-type

retract : ∀ e → recover (transport e) ≡ e
retract (equation _ _ _ _) = refl

injective : ∀ {e f} → transport e ≡ transport f → e ≡ f
injective {e} {f} h = trans (sym (retract e)) (trans (cong recover h) (retract f))

-- A local check compares two supplied fields. A historical check also
-- asks that the proposal belong to the original equation.
Local : Equation → Goal → Set
Local e g = transport e ≡ g

honest : ∀ e → Local e (transport e)
honest e = refl

fixed : ∀ e f → Local f (transport e) → f ≡ e
fixed e f h = injective h

-- Swapping just the evidence term fools a projection-only test.
wrong-evidence : Goal → Goal
wrong-evidence (typed Γ _ ty) = typed Γ point ty

still-extracts : ∀ e → extract (wrong-evidence (transport e)) ≡ just e
still-extracts (equation _ _ _ _) = refl

rejected : ∀ e → ¬ Local e (wrong-evidence (transport e))
rejected (equation _ _ _ _) ()

-- The trusted goal can serve as the entire record. Both the proposed
-- equation and its accompanying transport goal may be untrusted.
Checked : Goal → Equation → Goal → Set
Checked saved f g = Local f g × (g ≡ saved)

issued : ∀ e → Checked (transport e) e (transport e)
issued e = refl , refl

linked : ∀ e f g → Checked (transport e) f g → f ≡ e
linked e f g (h , k) = fixed e f (trans h k)

-- Conversely, literal linkage at any family of admitted equations
-- requires the trusted export to separate distinct equations there.
-- Other untrusted inputs are allowed, including receipts or evidence.
module Lower {I D W : Set} (original : I → Equation)
             (save : I → D) (offer : I → W)
             (Accept : D → W → Set)
             (passes : ∀ i → Accept (save i) (offer i))
             (exact : ∀ i j → Accept (save i) (offer j) → original i ≡ original j) where
  necessary : ∀ i j → save i ≡ save j → original i ≡ original j
  necessary i j h = exact i j (subst (λ d → Accept d (offer j)) (sym h) (passes j))

-- Concrete comparison with the minimum for semantic verification.
-- The target telescope has a neutral and a binary selector, the
-- former available to later requests even after the old z is gone.
module After where
  Γ : Context
  Γ = empty ▻ decl [] unit-type ▻ decl (unit-type ∷ unit-type ∷ []) unit-type

  render : U.Term 1 → Expr
  render U.star = point
  render U.z = meta 0 []
  render (U.R a b) = elim unit-type (render a) (render b)
  render (U.ask fzero a b) = meta 1 (render a ∷ render b ∷ [])

  -- Only the left inverse on generated expressions is used.
  parse : Expr → U.Term 1
  parse (meta 0 []) = U.z
  parse (elim unit-type a b) = U.R (parse a) (parse b)
  parse (meta 1 (a ∷ b ∷ [])) = U.ask fzero (parse a) (parse b)
  parse _ = U.star

  round : ∀ p → parse (render p) ≡ p
  round U.star = refl
  round U.z = refl
  round (U.R a b) rewrite round a | round b = refl
  round (U.ask fzero a b) rewrite round a | round b = refl

  raw : U.Term 1 → U.Term 1
  raw = U.sub V.forget

  base : U.Term 1 → Equation
  base p = equation Γ (elim unit-type b point) b unit-type
    where b = render (raw p)

  goal : U.Term 1 → Goal
  goal p = transport (base p)

  read : Goal → U.Term 1
  read g with recover g
  ... | equation _ _ r _ = parse r

  recovers : ∀ p → read (goal p) ≡ raw p
  recovers p = round (raw p)

  -- Exact quotient for raw goal comparison on this family.
  reflects : ∀ p q → goal p ≡ goal q → raw p ≡ raw q
  reflects p q h = trans (sym (recovers p)) (trans (cong read h) (recovers q))

  preserves : ∀ p q → raw p ≡ raw q → goal p ≡ goal q
  preserves p q h = cong (λ t → transport
    (equation Γ (elim unit-type (render t) point) (render t) unit-type)) h

  key : Goal → U.Term 1
  key g = U.nf (read g)

  supplies : ∀ p → key (goal p) ≡ V.residual p
  supplies p = cong U.nf (recovers p)

  -- From the current goal one may perform the old semantic check.
  -- This direction uses only the residual key, not a proof that
  -- the original transport goal was itself independently authorized.
  semantic : ∀ p b → V.Check (key (goal p)) b → V.Check (V.residual p) b
  semantic p b h = trans h (supplies p)

  private
    not-wrapped : ∀ (t y : U.Term 1) → ¬ (t ≡ U.R t y)
    not-wrapped U.star _ ()
    not-wrapped U.z _ ()
    not-wrapped (U.ask _ _ _) _ ()
    not-wrapped (U.R a b) y h = not-wrapped a b (left h)
      where
      left : ∀ {x y u v : U.Term 1} → U.R x y ≡ U.R u v → x ≡ u
      left refl = refl

  -- Equal semantic answers need not give the same raw goal.
  same-key : ∀ p → V.residual p ≡ V.residual (U.R p U.star)
  same-key p = refl

  different-goal : ∀ p → ¬ (goal p ≡ goal (U.R p U.star))
  different-goal p h = not-wrapped (raw p) U.star (reflects p (U.R p U.star) h)

  -- The raw goal itself cannot recover a distinction erased earlier.
  already-lost : goal U.star ≡ goal U.z
  already-lost = refl

  -- Both crossed pairs are rejected at a fixed original goal.
  swaps : ¬ (goal U.star ≡ goal B.probe)
  swaps h = V.separates (trans (sym (supplies U.star))
    (trans (cong key h) (supplies B.probe)))

  first-cross : ¬ (Local (base B.probe) (goal U.star))
  first-cross h = swaps (sym h)

  second-cross : ¬ (Local (base U.star) (goal B.probe))
  second-cross = swaps

  -- Replacing both fields gives a locally matching pair again.
  -- This says nothing about the earlier history that supplied it.
  both : Local (base U.star) (goal U.star) × Local (base B.probe) (goal B.probe)
  both = refl , refl

  module Swap {D W : Set} (save : U.Term 1 → D) (offer : U.Term 1 → W)
              (Accept : D → W → Set)
              (passes : ∀ p → Accept (save p) (offer p))
              (exact : ∀ p q → Accept (save p) (offer q) → base p ≡ base q) where
    module L = Lower base save offer Accept passes exact

    no-common-record : ¬ (save U.star ≡ save B.probe)
    no-common-record e = swaps (cong transport (L.necessary U.star B.probe e))

    finer-than-key : ∀ p → ¬ (save p ≡ save (U.R p U.star))
    finer-than-key p e = different-goal p (cong transport (L.necessary p (U.R p U.star) e))
