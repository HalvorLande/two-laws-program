{-# OPTIONS --safe --without-K #-}

module Wall1.SealedSubstitution where

-- A substitution theorem about the production representation.
-- It acts on raw syntax. No Agda equality between the raw redex and
-- its reduct, or authority to extend the Rust conversion relation,
-- is inferred from the presence of the equation in a list.
open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.List using ([]; _∷_)
open import LawV2.GenericSubstitutionNaturality
open import LawV2.SelfContainmentGenerativity using (¬_)
open import Wall1.FirstStep using (Response)

private
  variable V W Z : Set

-- The extra variables can have arbitrary instantiations. Only the
-- images of the public variables are compared.
discharge-cong : {σ τ : Sub V W} → σ ≗ τ → (d : Discharge V) →
  reindex-discharge σ d ≡ reindex-discharge τ d
discharge-cong h (discharge-data fs es) =
  cong₂ discharge-data (map-list-ext (subst-cong h) fs) (map-list-ext (subst-eq-cong h) es)

grammar-cong : {σ τ : Sub V W} → σ ≗ τ → (G : SealedPublicGrammar V) →
  reindex-grammar σ G ≡ reindex-grammar τ G
grammar-cong h (sealed-grammar n exports ops) =
  cong₂ (sealed-grammar n) (subst-tel-cong h exports)
    (map-list-ext (reindex-op-sig-cong (liftN-sub-cong n h)) ops)

module Old {V W Z : Set} (i : Sub V W) (σ τ : Sub W Z) (agree : (σ ∘s i) ≗ (τ ∘s i)) where
  term : (t : KTm V) → subst σ (subst i t) ≡ subst τ (subst i t)
  term t = trans (subst-comp σ i t)
    (trans (subst-cong agree t) (sym (subst-comp τ i t)))

  equation : (e : EqContract V) → subst-eq σ (subst-eq i e) ≡ subst-eq τ (subst-eq i e)
  equation e = trans (subst-eq-comp σ i e)
    (trans (subst-eq-cong agree e) (sym (subst-eq-comp τ i e)))

  grammar : (g : SealedPublicGrammar V) →
    reindex-grammar σ (reindex-grammar i g) ≡ reindex-grammar τ (reindex-grammar i g)
  grammar g = trans (functor-grammar-comp σ i g)
    (trans (grammar-cong agree g) (sym (functor-grammar-comp τ i g)))

  discharge : (d : Discharge V) →
    reindex-discharge σ (reindex-discharge i d) ≡ reindex-discharge τ (reindex-discharge i d)
  discharge d = trans (functor-discharge-comp σ i d)
    (trans (discharge-cong agree d) (sym (functor-discharge-comp τ i d)))

  -- Any shared evaluator at a fixed request preserves that readout.
  observe : {T : Set} (read : Discharge Z → T) (d : Discharge V) →
    read (reindex-discharge σ (reindex-discharge i d)) ≡
    read (reindex-discharge τ (reindex-discharge i d))
  observe read d = cong read (discharge d)

weaken : (n : Nat) → Sub V (LiftN n V)
weaken zero = id-sub
weaken (suc n) = weaken n ∘s (k-var ∘ free)

-- The archived one-nullary fresh-head schema. The global ordinal
-- names one head, fixed throughout all substitutions.
module UnitRule (head : Nat) where
  filler : KTm V → KTm V → KTm V
  filler P b = k-app (k-app (k-global head) P) b

  beta : KTm V → KTm V → EqContract V
  beta P b = eq-contract (k-app (filler P b) k-unit) b (k-app P k-unit)

  linked : KTm V → KTm V → Discharge V
  linked P b = discharge-data (filler P b ∷ []) (beta P b ∷ [])

  remains-linked : (σ : Sub V W) (P b : KTm V) →
    reindex-discharge σ (linked P b) ≡ linked (subst σ P) (subst σ b)
  remains-linked σ P b = refl

  -- This is the closure of the single specified rule under substitution.
  -- No judgment about typing of arbitrary untrusted requests is made.
  data Instance {V : Set} : EqContract V → Set where
    rule : (P b : KTm V) → Instance (beta P b)

  reindex : (σ : Sub V W) (e : EqContract V) → Instance e → Instance (subst-eq σ e)
  reindex σ _ (rule P b) = rule (subst σ P) (subst σ b)

  -- De Bruijn order is b, P. Reinsert at any finite private depth.
  original : Discharge (Fin 2)
  original = linked (k-var (fsuc fzero)) (k-var fzero)

  extras : (n : Nat) (σ τ : Sub (LiftN n (Fin 2)) Z) →
    ((σ ∘s weaken n) ≗ (τ ∘s weaken n)) →
    reindex-discharge σ (reindex-discharge (weaken n) original) ≡
    reindex-discharge τ (reindex-discharge (weaken n) original)
  extras n σ τ h = Old.discharge (weaken n) σ τ h original

-- Semantic force of an ACTUAL exported beta witness. This is a
-- propositional observation law for an arbitrary supplied response,
-- independent of the preceding raw-syntax calculation.
module Meaning {A : Set} {a : A} (H : Set) (run : H → Response A a) where
  stable : (P : A → Set) (b : P a) (u v : H) →
    Response.use (run u) P b a ≡ Response.use (run v) P b a
  stable P b u v = trans (Response.compute (run u) P b)
                        (sym (Response.compute (run v) P b))

  -- With X fixed and the constant motive, any externally supplied
  -- x is recovered. The rule does not produce the first such x.
  replay : {X : Set} (x : X) (u : H) →
    Response.use (run u) (λ _ → X) x a ≡ x
  replay x u = Response.compute (run u) _ x

  changed-input : (u v : H) →
    ¬ (Response.use (run u) (λ _ → Bool) false a ≡
       Response.use (run v) (λ _ → Bool) true a)
  changed-input u v eq = different
    (trans (sym (replay false u)) (trans eq (replay true v)))
    where
    different : ¬ (false ≡ true)
    different ()
