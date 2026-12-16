{-# OPTIONS --safe --without-K #-}

module Wall1.FunIndexClosedSyntax where

open import Agda.Builtin.Sigma using (Σ; _,_)
open import LawV2.GenericSubstitutionNaturality
open import Wall1.TransportJoin using (_≈_)
open import Wall1.ReflectBackend using (Lookup; add)
import Wall1.ConsumerSyntax as K
import Wall1.CompositionSyntax as C

-- An upper bound on small objects. All terms, annotations, cuts and
-- equations use the existing KTm syntax. A context has one designated
-- family and arbitrary ordinary term declarations. There is no term
-- variable ranging over the universe and no formation of universes.
record Context (V : Set) : Set₁ where
  constructor ctx
  field
    family : KTm V
    slot : Lookup V
open Context public

private variable
  V W : Set
  Γ : Context V
  Δ : Context W

infixl 6 _▻_
_▻_ : Context V → KTm V → Context (Lift V)
Γ ▻ A = ctx (C.up (family Γ)) (add (slot Γ) A)

-- A replacement for a family need only produce a small type on a
-- generic index. It can be a new family, a constant or a dependent
-- expression referring to any of the target declarations.
test : Context V → Sub V W → KTm (Lift W)
test Γ σ = k-app (C.up (subst σ (family Γ))) C.here

mutual
  data Form {V : Set} (Γ : Context V) : KTm V → Set₁ where
    unit : Form Γ k-unit-ty
    at : ∀ {i} → Der Γ i k-unit-ty → Form Γ (k-app (family Γ) i)
    pi : ∀ {A D} → Form Γ A → Form (Γ ▻ A) D → Form Γ (k-pi A D)
    sig : ∀ {A D} → Form Γ A → Form (Γ ▻ A) D → Form Γ (k-sigma A D)
    conv : ∀ {A B} → Form Γ A → A ≈ B → Form Γ B
    use : ∀ {M i} → Form Γ (k-app M k-unit) → Der Γ i k-unit-ty → Form Γ (k-app M i)
    cut : ∀ {W Δ σ A} → Form {W} Δ A → Maps Δ Γ σ → Form Γ (subst σ A)

  data Der {V : Set} (Γ : Context V) : KTm V → KTm V → Set₁ where
    var : ∀ {x A} → slot Γ x A → Der Γ (k-var x) A
    point : Der Γ k-unit k-unit-ty
    lam : ∀ {A b D} → Form Γ A → Der (Γ ▻ A) b D → Der Γ (k-lam A b) (k-pi A D)
    app : ∀ {f x A D} → Der Γ f (k-pi A D) → Der Γ x A → Der Γ (k-app f x) (C.cut x D)
    pair : ∀ {A D x y} → Form Γ (k-sigma A D) → Der Γ x A → Der Γ y (C.cut x D) →
           Der Γ (k-pair (k-sigma A D) x y) (k-sigma A D)
    first : ∀ {x A D} → Der Γ x (k-sigma A D) → Der Γ (k-fst x) A
    second : ∀ {x A D} → Der Γ x (k-sigma A D) → Der Γ (k-snd x) (C.cut (k-fst x) D)
    use : ∀ M {m i} → Der Γ m (k-app M k-unit) → Der Γ i k-unit-ty →
          Der Γ (K.use M m i) (k-app M i)
    conv : ∀ {t A B} → Der Γ t A → A ≈ B → Der Γ t B
    term : ∀ {t u A} → Der Γ t A → t ≈ u → Der Γ u A
    cut : ∀ {W Δ σ t A} → Der {W} Δ t A → Maps Δ Γ σ → Der Γ (subst σ t) (subst σ A)
    -- Even grant retyping along arbitrary Unit endpoints in arbitrary
    -- predicates. This additional rule is an upper bound only.
    along : ∀ D {t i j} → Der Γ i k-unit-ty → Der Γ j k-unit-ty →
            Der Γ t (C.cut i D) → Der Γ t (C.cut j D)

  data Maps {V W : Set} (Γ : Context V) (Δ : Context W) (σ : Sub V W) : Set₁ where
    assign : Form (Δ ▻ k-unit-ty) (test Γ σ) →
             (∀ {x A} → slot Γ x A → Der Δ (σ x) (subst σ A)) → Maps Γ Δ σ
