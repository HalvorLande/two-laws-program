{-# OPTIONS --safe --without-K #-}

module Wall1.FirstStep where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import LawV2.SelfContainmentGenerativity
  using (⊥; ⊤; tt; ¬_; sym; subst; GuardedStep; AcceptS0)

-- If a retraction of a proposed extension preserves the whole old
-- contract, every discharge descends. This includes shared premises and
-- computation ports. Checking the two sides of a proposed equation alone
-- would not supply this hypothesis. A concrete compiler must prove descent.

DischargesDescend : GuardedStep → Set
DischargesDescend G =
  (o : Obligation) → DischargeProof o → DerivableInB o
  where open GuardedStep G

retraction-blocks-S0 : (G : GuardedStep) → DischargesDescend G → ¬ AcceptS0 G
retraction-blocks-S0 G descend accepted =
  disp-disjoint live-obl
    (descend live-obl (total-discharge live-obl live-underiv))
    live-underiv
  where
    open GuardedStep G
    open AcceptS0 accepted

-- In particular, an extension made entirely of free aliases cannot be
-- accepted. This uses the existing unpaid-discharge law, without a
-- numerical productivity test or a fixed activation policy.

unpaid-blocks-S0 :
  (G : GuardedStep) →
  ((k : GuardedStep.Clause G) → ¬ GuardedStep.IsPaid G k) →
  ¬ AcceptS0 G
unpaid-blocks-S0 G free =
  retraction-blocks-S0 G
    (λ o d → GuardedStep.unpaid-discharge-in-B G d (λ k _ → free k))

-- External semantics of the B3 use and linked computation question.
-- Interpret the one-nullary signature as A : Set, a : A, with no owner
-- η, initiality or elimination rule assumed. P ranges over small families.
-- Quantification over all such families stays in Set₁. Identity types
-- below belong to the metatheory and are not added to the founding syntax.

Use : (A : Set) → A → Set₁
Use A a = (P : A → Set) → P a → (x : A) → P x

record Response (A : Set) (a : A) : Set₁ where
  field
    use     : Use A a
    compute : (P : A → Set) (b : P a) → use P b a ≡ b

Contraction : (A : Set) → A → Set
Contraction A a = (x : A) → a ≡ x

use-forces-contraction : {A : Set} {a : A} → Use A a → Contraction A a
use-forces-contraction {a = a} use = use (λ x → a ≡ x) refl

-- The converse gives propositional β. The cancellation proof does not
-- make the equation a judgmental reduction in the registered kernel.

private
  cancel : {A : Set} {x y : A} (P : A → Set) (p : x ≡ y) (b : P y) →
           subst P p (subst P (sym p) b) ≡ b
  cancel P refl b = refl

contraction-gives-response :
  {A : Set} {a : A} → Contraction A a → Response A a
contraction-gives-response {a = a} h = record
  { use     = λ P b x → subst P (h x) (subst P (sym (h a)) b)
  ; compute = λ P b → cancel P (h a) b
  }

-- The small family below separates the two points even with ordinary
-- dependent products and sums available. This refutes a solution valid
-- for every pointed owner. It is not a model of an already initial Unit
-- or a proof of soundness for the full kernel or its admission protocol.

separating-family : Bool → Set
separating-family false = ⊤
separating-family true  = ⊥

no-two-point-use : Use Bool false → ⊥
no-two-point-use use = use separating-family tt true

no-uniform-response : ((A : Set) (a : A) → Response A a) → ⊥
no-uniform-response r = no-two-point-use (Response.use (r Bool false))

-- Application requires both an actually live root and an interpretation
-- of its discharges in this model. Deferring that question or adding a
-- rule specific to the owner changes the hypotheses.

live-root-blocks-generic-step :
  (G : GuardedStep) (root : GuardedStep.Obligation G) →
  GuardedStep.UnderivInB G root →
  (GuardedStep.DischargeProof G root → Use Bool false) →
  ¬ AcceptS0 G
live-root-blocks-generic-step G root live interpret accepted =
  no-two-point-use (interpret (AcceptS0.total-discharge accepted root live))
