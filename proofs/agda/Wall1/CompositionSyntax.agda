{-# OPTIONS --safe --without-K #-}

module Wall1.CompositionSyntax where

-- Raw terms in the production representation. A contract here records
-- the application, its outer beta reduct and the instantiated type.
-- It asserts neither that its premises are typed nor that an authority
-- accepts their composition. Globals are fixed across every reindexing.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat)
open import LawV2.GenericSubstitutionNaturality
open EqContract using (lhs; rhs; ty)
import Wall1.SealedSubstitution as S

private
  variable V W Z : Set

up : KTm V → KTm (Lift V)
up = rename free

here : KTm (Lift V)
here = k-var bound

-- Replace just the innermost variable, removing its binder. All other
-- variables refer back to the context in which the argument is supplied.
one : KTm V → Sub (Lift V) V
one a bound = a
one a (free v) = k-var v

cut : KTm V → KTm (Lift V) → KTm V
cut a t = subst (one a) t

drop : ∀ (a t : KTm V) → cut a (up t) ≡ t
drop a t = trans (subst-rename-fusion (one a) free t) (subst-id t)

under : (σ : Sub V W) (t : KTm V) →
        subst (lift-sub σ) (up t) ≡ up (subst σ t)
under σ t = trans (subst-rename-fusion (lift-sub σ) free t)
                  (sym (rename-subst-fusion free σ t))

square : (σ : Sub V W) (a : KTm V) →
         (σ ∘s one a) ≗ (one (subst σ a) ∘s lift-sub σ)
square σ a bound = refl
square σ a (free v) = sym (drop (subst σ a) (σ v))

-- This covers arbitrary nested binders inside both the body and the
-- codomain, with no closedness or linearity assumption on the operand.
cut-subst : (σ : Sub V W) (a : KTm V) (t : KTm (Lift V)) →
  subst σ (cut a t) ≡ cut (subst σ a) (subst (lift-sub σ) t)
cut-subst σ a t = trans (subst-comp σ (one a) t)
  (trans (subst-cong (square σ a) t)
         (sym (subst-comp (one (subst σ a)) (lift-sub σ) t)))

cut-rename : (ρ : V → W) (a : KTm V) (t : KTm (Lift V)) →
  rename ρ (cut a t) ≡ cut (rename ρ a) (rename (lift-ren ρ) t)
cut-rename ρ a t = trans (rename-subst-fusion ρ (one a) t)
  (trans (subst-cong agree t)
         (sym (subst-rename-fusion (one (rename ρ a)) (lift-ren ρ) t)))
  where
  agree : (rename ρ ∘ one a) ≗ (one (rename ρ a) ∘ lift-ren ρ)
  agree bound = refl
  agree (free _) = refl

application : (A : KTm V) (B body : KTm (Lift V)) (a : KTm V) → EqContract V
application A B body a =
  eq-contract (k-app (k-lam A body) a) (cut a body) (cut a B)

natural : (σ : Sub V W) → ∀ A B body a →
  subst-eq σ (application A B body a) ≡
  application (subst σ A) (subst (lift-sub σ) B)
              (subst (lift-sub σ) body) (subst σ a)
natural σ A B body a = cong₃ eq-contract refl (cut-subst σ a body) (cut-subst σ a B)

renamed : (ρ : V → W) → ∀ A B body a →
  rename-eq ρ (application A B body a) ≡
  application (rename ρ A) (rename (lift-ren ρ) B)
              (rename (lift-ren ρ) body) (rename ρ a)
renamed ρ A B body a = cong₃ eq-contract refl (cut-rename ρ a body) (cut-rename ρ a B)

-- The following directed reduction only models outer lambda steps
-- and steps in function position. It never rewrites an opaque global.
infix 4 _↝_
data _↝_ {V : Set} : KTm V → KTm V → Set where
  beta : ∀ A t a → k-app (k-lam A t) a ↝ cut a t
  left : ∀ {f g} → f ↝ g → ∀ a → k-app f a ↝ k-app g a

stable : (σ : Sub V W) {t u : KTm V} → t ↝ u → subst σ t ↝ subst σ u
stable σ (beta A t a) rewrite cut-subst σ a t = beta _ _ _
stable σ (left s a) = left (stable σ s) _

-- Concrete open test. The arguments of e are L, R and T. F is a
-- variable or a term intended at T → U₀. The domain EqL quantifies
-- over small families, so it lives one level above the result type.
module Test where
  family : EqContract V → KTm V
  family e = k-pi (ty e) (k-sort 0)

  source : EqContract V → KTm (Lift V)
  source e = k-app here (up (lhs e))

  domain : EqContract V → KTm V
  domain e = k-pi (family e) (k-pi (source e) (up (k-app here (up (rhs e)))))

  -- Shape of the experimental checker's body at an authorized equation.
  -- Writing it here supplies neither authorization nor target conversion.
  raw : EqContract V → KTm V
  raw e = k-lam (family e) (k-lam (source e) here)

  -- G(z) = F(L) → F(z). Only the codomain moves.
  G : EqContract V → KTm V → KTm V
  G e F = k-lam (ty e)
    (k-pi (up (k-app F (lhs e))) (k-app (up (up F)) (up here)))

  launch : EqContract V → KTm V → KTm V
  launch e F = k-lam (k-app F (lhs e)) here

  output : EqContract V → KTm V → KTm V
  output e F = k-pi (k-app F (lhs e)) (up (k-app F (rhs e)))

  body : EqContract V → KTm V → KTm (Lift V)
  body e F = k-app (k-app here (up (G e F))) (up (launch e F))

  K : EqContract V → KTm V → KTm V
  K e F = k-lam (domain e) (body e F)

  K-type : EqContract V → KTm V → KTm V
  K-type e F = k-pi (domain e) (up (output e F))

  call : EqContract V → KTm V → KTm V → KTm V
  call e F q = k-app (k-app q (G e F)) (launch e F)

  request : EqContract V → KTm V → KTm V → EqContract V
  request e F q = application (domain e) (up (output e F)) (body e F) q

  -- The outer redex, reduction, and type all agree with the target
  -- schema for arbitrary raw arguments, including a neutral operand.
  exact : ∀ (e : EqContract V) F q →
    request e F q ≡ eq-contract (k-app (K e F) q) (call e F q) (output e F)
  exact e F q = cong₃ eq-contract refl
    (cong₂ k-app (cong (k-app q) (drop q (G e F))) (drop q (launch e F)))
    (drop q (output e F))

  first : ∀ (e : EqContract V) F q → k-app (K e F) q ↝ call e F q
  first e F q = replace (cong rhs (exact e F q)) (beta (domain e) (body e F) q)
    where
    replace : ∀ {t u v} → u ≡ v → t ↝ u → t ↝ v
    replace refl s = s

  -- Raw q G id returns id. This explains identity at the source only.
  second : ∀ (e : EqContract V) F →
    call e F (raw e) ↝ k-app (k-lam (k-app (G e F) (lhs e)) here) (launch e F)
  second e F = left (replace (drop (G e F) (lhs e))
    (beta (family e) (k-lam (source e) here) (G e F))) (launch e F)
    where
    replace : ∀ {s u v} → u ≡ v →
      s ↝ k-lam (k-app (G e F) u) here → s ↝ k-lam (k-app (G e F) v) here
    replace refl step = step

  third : ∀ (e : EqContract V) F →
    k-app (k-lam (k-app (G e F) (lhs e)) here) (launch e F) ↝ launch e F
  third e F = beta _ here _

  private
    source-map : (σ : Sub V W) (e : EqContract V) →
      subst (lift-sub σ) (source e) ≡ source (subst-eq σ e)
    source-map σ e = cong (k-app here) (under σ (lhs e))

    domain-map : (σ : Sub V W) (e : EqContract V) →
      subst σ (domain e) ≡ domain (subst-eq σ e)
    domain-map σ e = cong (k-pi _) (cong₂ k-pi (source-map σ e)
      (trans (under (lift-sub σ) (k-app here (up (rhs e))))
        (cong (up ∘ k-app here) (under σ (rhs e)))))

    G-map : ∀ (σ : Sub V W) (e : EqContract V) F →
      subst σ (G e F) ≡ G (subst-eq σ e) (subst σ F)
    G-map σ e F = cong (k-lam _) (cong₂ k-pi (under σ (k-app F (lhs e)))
      (cong₂ k-app (trans (under (lift-sub σ) (up F)) (cong up (under σ F))) refl))

  raw-map : (σ : Sub V W) (e : EqContract V) →
    subst σ (raw e) ≡ raw (subst-eq σ e)
  raw-map σ e = cong (k-lam _) (cong (λ T → k-lam T here) (source-map σ e))

  output-map : ∀ (σ : Sub V W) (e : EqContract V) F →
    subst σ (output e F) ≡ output (subst-eq σ e) (subst σ F)
  output-map σ e F = cong (k-pi _) (under σ (k-app F (rhs e)))

  K-map : ∀ (σ : Sub V W) (e : EqContract V) F →
    subst σ (K e F) ≡ K (subst-eq σ e) (subst σ F)
  K-map σ e F = cong₂ k-lam (domain-map σ e)
    (cong₂ k-app (cong (k-app here) (trans (under σ (G e F)) (cong up (G-map σ e F))))
      (under σ (launch e F)))

  K-type-map : ∀ (σ : Sub V W) (e : EqContract V) F →
    subst σ (K-type e F) ≡ K-type (subst-eq σ e) (subst σ F)
  K-type-map σ e F = cong₂ k-pi (domain-map σ e)
    (trans (under σ (output e F)) (cong up (output-map σ e F)))

  request-map : ∀ (σ : Sub V W) (e : EqContract V) F q →
    subst-eq σ (request e F q) ≡ request (subst-eq σ e) (subst σ F) (subst σ q)
  request-map σ e F q = trans (cong (subst-eq σ) (exact e F q))
    (trans (cong₃ eq-contract (cong₂ k-app (K-map σ e F) refl)
      (cong₂ k-app (cong (k-app (subst σ q)) (G-map σ e F)) refl)
      (output-map σ e F))
      (sym (exact (subst-eq σ e) (subst σ F) (subst σ q))))

-- Specialize to the same one-nullary schema as the older public
-- contract in SealedSubstitution. Its source stays linked even beneath
-- fresh private binders. In particular we do not vary the global head.
module UnitRule (head : Nat) where
  module U = S.UnitRule head

  trial : (P b F : KTm V) → EqContract V
  trial P b F = Test.request (U.beta P b) F (Test.raw (U.beta P b))

  specialize : (σ : Sub V W) (P b F : KTm V) →
    subst-eq σ (trial P b F) ≡ trial (subst σ P) (subst σ b) (subst σ F)
  specialize σ P b F = trans (Test.request-map σ e F (Test.raw e))
    (cong (Test.request (subst-eq σ e) (subst σ F)) (Test.raw-map σ e))
    where e = U.beta P b

  -- (P : Unit → U₀, b : P(*), F : P(*) → U₀), newest variable first.
  original : EqContract (Fin 3)
  original = trial (k-var (fsuc (fsuc fzero))) (k-var (fsuc fzero)) (k-var fzero)

  instantiated : (σ : Sub (Fin 3) W) →
    subst-eq σ original ≡ trial (σ (fsuc (fsuc fzero))) (σ (fsuc fzero)) (σ fzero)
  instantiated σ = specialize σ _ _ _

  extras : (n : Nat) (σ τ : Sub (LiftN n (Fin 3)) Z) →
    ((σ ∘s S.weaken n) ≗ (τ ∘s S.weaken n)) →
    subst-eq σ (subst-eq (S.weaken n) original) ≡
    subst-eq τ (subst-eq (S.weaken n) original)
  extras n σ τ h = S.Old.equation (S.weaken n) σ τ h original

-- Trace the two inner Pi eliminations, canonically substituting G and
-- id into the dependent codomains. This is the second route to the
-- output already computed by the external application of K.
module Inner where
  open Test

  arrow : KTm V → KTm V → KTm V
  arrow a b = k-pi a (up b)

  -- domain e = Pi (family e) (codomain e)
  codomain : EqContract V → KTm (Lift V)
  codomain e = arrow (source e) (k-app here (up (rhs e)))

  predicate : ∀ (e : EqContract V) D → cut D (codomain e) ≡
    arrow (k-app D (lhs e)) (k-app D (rhs e))
  predicate e D = cong₂ k-pi (cong (k-app D) (drop D (lhs e)))
    (trans (under (one D) (k-app here (up (rhs e))))
      (cong (up ∘ k-app D) (drop D (rhs e))))

  evidence : ∀ (e : EqContract V) F →
    cut (launch e F) (up (k-app (G e F) (rhs e))) ≡ k-app (G e F) (rhs e)
  evidence e F = drop _ _

  -- G L computes to the endomorphism type for which id is the test
  -- input. G R computes to the function type recorded by request.
  at : ∀ (e : EqContract V) F x →
    k-app (G e F) x ↝ arrow (k-app F (lhs e)) (k-app F x)
  at e F x = replace shape (beta (ty e) family-body x)
    where
    family-body = k-pi (up (k-app F (lhs e))) (k-app (up (up F)) (up here))
    shape : cut x family-body ≡ arrow (k-app F (lhs e)) (k-app F x)
    shape = cong₂ k-pi (drop x (k-app F (lhs e)))
      (cong₂ k-app (trans (under (one x) (up F)) (cong up (drop x F))) refl)
    replace : ∀ {s u v} → u ≡ v → s ↝ u → s ↝ v
    replace refl step = step

  target : ∀ (e : EqContract V) F q →
    k-app (G e F) (rhs e) ↝ ty (request e F q)
  target e F q = adjust (cong ty (exact e F q)) (at e F (rhs e))
    where
    adjust : ∀ {s u v} → u ≡ v → s ↝ v → s ↝ u
    adjust refl step = step

-- Changing R can leave the reduced raw term literally untouched,
-- including its binder annotations. The output type recovers R.
-- Thus accepting an untyped reduct as evidence would lose information.
module Endpoint {V : Set} (T L F : KTm V) where
  open Test
  e : KTm V → EqContract V
  e R = eq-contract L R T

  same-term : ∀ R S → call (e R) F (raw (e R)) ≡ call (e S) F (raw (e S))
  same-term R S = refl

  private
    right : ∀ {A B C D} → k-pi {V} A B ≡ k-pi C D → B ≡ D
    right refl = refl
    argument : ∀ {A B C D} → k-app {V} A B ≡ k-app C D → B ≡ D
    argument refl = refl

  reflects : ∀ R S → output (e R) F ≡ output (e S) F → R ≡ S
  reflects R S p = argument (trans (sym (drop F (k-app F R)))
    (trans (cong (cut F) (right p)) (drop F (k-app F S))))

-- The result of plain Pi elimination itself needs no lambda head.
-- A neutral f has the same codomain substitution law but does not
-- receive an outer beta step from this calculation.
record Claim (V : Set) : Set where
  constructor ascribe
  field
    term type : KTm V

reindex : Sub V W → Claim V → Claim W
reindex σ (ascribe t T) = ascribe (subst σ t) (subst σ T)

apply : KTm V → KTm (Lift V) → KTm V → Claim V
apply f B a = ascribe (k-app f a) (cut a B)

apply-map : ∀ (σ : Sub V W) f B a →
  reindex σ (apply f B a) ≡ apply (subst σ f) (subst (lift-sub σ) B) (subst σ a)
apply-map σ f B a = cong (ascribe _) (cut-subst σ a B)

lambda : ∀ (A : KTm V) B body a →
  apply (k-lam A body) B a ≡
  ascribe (lhs (application A B body a)) (ty (application A B body a))
lambda A B body a = refl
