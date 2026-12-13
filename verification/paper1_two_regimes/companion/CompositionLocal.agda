{-# OPTIONS --safe --without-K #-}

module CompositionLocal where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; suc)
open import CompositionBridge
open import CompositionClient using (module Example; module Client; domain; operand; output; K; call; plug-K; here; identity)
open import CompositionDependent using (module Dependent)
open import LawV2.LambdaUnit.SubstitutionReduction
  using (single; instantiate-weaken; beta-contractum-naturality; public-delta-naturality)
open import LawV2.LambdaUnit.SubstitutionTypingV3 using (TypedSubstitution; lifted-entry-equality)

-- How much authority does ONE open specialization need? The source
-- system only has reflexive replacement. Its clients cannot use the
-- equation to manufacture the missing operand. The target admits one
-- EXACT external premise q : Q at Δ and no replacement rule at all.
-- It permits weakening under binders but has no general substitution
-- rule. This is a relative derivation, not authentication of that premise.
module One (S : Signature) {W : Set} (Ω : Context W) (T₀ L₀ : Tm W) where
  module Old = Rules S Ω T₀ L₀ L₀
  private
    variable
      X Y : Set
      Γ : Context X
      Ψ : Context Y

  module At {V : Set} (Δ : Context V) (q Q : Tm V) where
    data J : {U : Set} → Context U → Tm U → Tm U → Set₁ where
      given : J Δ q Q
      wk : ∀ {A t U} → J Γ t U → J (extend-context Γ A) (weaken t) (weaken U)
      sortJ : (n : Nat) → J Γ (sort n) (sort (suc n))
      unitJ : J Γ unit unit-type
      oneJ : J Γ unit-type (sort 0)
      varJ : (x : X) → J {X} Γ (var x) (Γ x)
      globalJ : ∀ {n e} → lookup-global S n ≡ just e →
        S ⊢ empty-context ∶ closed (declared-type e) ∶ sort (declared-universe e) →
        J Γ (global n) (closed (declared-type e))
      piJ : ∀ {A B m n} → J Γ A (sort m) → J (extend-context Γ A) B (sort n) →
        J Γ (pi A B) (sort (m max n))
      lamJ : ∀ {A t B n} → J Γ A (sort n) → J (extend-context Γ A) t B →
        J Γ (lam A t) (pi A B)
      appJ : ∀ {A B f a} → J Γ f (pi A B) → J Γ a A → J Γ (app f a) (instantiate B a)
      foldJ : ∀ {A B a d n} → J Γ A (sort 0) → J (extend-context Γ A) B (sort n) →
        J Γ a A → J Γ d (instantiate B a) → J Γ d (app (lam A B) a)
      unfoldJ : ∀ {A B a d n} → J Γ A (sort 0) → J (extend-context Γ A) B (sort n) →
        J Γ a A → J Γ d (app (lam A B) a) → J Γ d (instantiate B a)

    cast : ∀ {t u A B} → t ≡ u → A ≡ B → J Γ t A → J Γ u B
    cast refl refl d = d

    Images : Context X → Context Y → (X → Tm Y) → Set₁
    Images α δ σ = ∀ x → J δ (σ x) (substitute σ (α x))

    lift : ∀ {σ} → Images Γ Ψ σ → (A : _) →
      Images (extend-context Γ A) (extend-context Ψ (substitute σ A)) (lift-substitution σ)
    lift {σ = σ} h A bound = cast refl (lifted-entry-equality σ A) (varJ bound)
    lift {Γ = Γ} {σ = σ} h A (free x) =
      cast refl (lifted-entry-equality σ (Γ x)) (wk (h x))

    specialize : ∀ {t A σ} → Images Γ Ψ σ → Old.D Γ t A → J Ψ (substitute σ t) (substitute σ A)
    specialize h (Old.sortD n) = sortJ n
    specialize h Old.oneD = oneJ
    specialize h Old.unitD = unitJ
    specialize h (Old.varD x) = h x
    specialize {σ = σ} h (Old.globalD {e = e} ok ty) =
      cast refl (sym (public-delta-naturality σ (declared-type e))) (globalJ ok ty)
    specialize h (Old.piD a b) = piJ (specialize h a) (specialize (lift h _) b)
    specialize h (Old.lamD a t) = lamJ (specialize h a) (specialize (lift h _) t)
    specialize {σ = σ} h (Old.appD {B = B} f a) =
      cast refl (sym (beta-contractum-naturality σ B _)) (appJ (specialize h f) (specialize h a))
    specialize {σ = σ} h (Old.foldD {B = B} a b t d) =
      foldJ (specialize h a) (specialize (lift h _) b)
        (specialize h t) (cast refl (beta-contractum-naturality σ B _) (specialize h d))
    specialize {σ = σ} h (Old.unfoldD {B = B} a b t d) =
      cast refl (sym (beta-contractum-naturality σ B _))
        (unfoldJ (specialize h a) (specialize (lift h _) b) (specialize h t) (specialize h d))
    specialize h (Old.replaceD _ _ _ refl refl _ d) = specialize h d

    include-old : ∀ {t A} → Old.D Γ t A → J Γ t A
    include-old {Γ = Γ} {t} {A} d = cast (substitution-identity t) (substitution-identity A)
      (specialize {σ = var} (λ x → cast refl (sym (substitution-identity (Γ x))) (varJ x)) d)

    plug : Images (extend-context Δ Q) Δ (single q)
    plug bound = cast refl (sym (instantiate-weaken Q q)) given
    plug (free x) = cast refl (sym (instantiate-weaken (Δ x) q)) (varJ x)

    cut : ∀ {b B} → Old.D (extend-context Δ Q) b B → J Δ (instantiate b q) (instantiate B q)
    cut = specialize plug

  -- Reindex the old open derivation, then use exactly the reindexed
  -- external premise in Ψ. The result literally types the reindexing
  -- of the earlier answer. A certificate for the premise in Ψ must
  -- be provided again. It cannot be inferred from a token in Γ.
  module Along {X Y : Set} {Γ : Context X} {Ψ : Context Y} {σ : X → Tm Y}
               (h : Old.Map Γ Ψ σ) (q Q : Tm X) where
    module New = At Ψ (substitute σ q) (substitute σ Q)
    open New using (J)
    natural : ∀ {b B} → Old.D (extend-context Γ Q) b B →
      J Ψ (substitute σ (instantiate b q)) (substitute σ (instantiate B q))
    natural {b} {B} d = New.cast (sym (beta-contractum-naturality σ b q))
      (sym (beta-contractum-naturality σ B q))
      (New.cut (Old.reindex (Old.liftD h Q) d))

    formed : ∀ {B n} → Old.D (extend-context Γ Q) B (sort n) →
      J Ψ (substitute σ (instantiate B q)) (sort n)
    formed d = natural d

    applied : ∀ {f B} → Old.D Γ f (pi Q B) →
      J Ψ (substitute σ (app f q)) (substitute σ (instantiate B q))
    applied {B = B} d = New.cast refl (sym (beta-contractum-naturality σ B q))
      (New.appJ (New.include-old (Old.reindex h d)) New.given)

  module Stock {X Y : Set} {Γ : Context X} {Ψ : Context Y} {σ : X → Tm Y}
               (h : TypedSubstitution S Γ Ψ σ) (q Q : Tm X) =
    Along {Γ = Γ} {Ψ = Ψ} {σ = σ} (Old.stockMap h) q Q

  -- A different premise. A contextual rule *already applied* to a
  -- generic element suffices for the small operator. No term quantifying
  -- over families or use of a large function domain occurs here.
  module Small {X : Set} {Γ : Context X} {A B : Tm X}
               (src : Old.D Γ A (sort 0)) (dst : Old.D Γ B (sort 0)) where
    module Local = At (extend-context Γ A) here (weaken B)
    open Local
    forms : J Γ (pi A (weaken B)) (sort 0)
    forms = piJ (include-old src) (wk (include-old dst))

    abstracted : J Γ (lam A here) (pi A (weaken B))
    abstracted = lamJ (include-old src) given

-- Both open clients type with only reflexive replacement. Then the
-- application and its outer reduct require just one local premise.
module Unit where
  open Example using (S; Ω; T₀; L₀; Γ; T; L; R; F; ambient; left; right)
  module Scope = One S Ω T₀ L₀
  open Scope.Old using (wkD; varD; old)
  module K₁ = Client.Open S Ω T₀ L₀ L₀ {Γ = Γ}
    (wkD (old ambient)) (wkD (old left)) (wkD (old right)) (varD bound)
  module H = Dependent.Open S Ω T₀ L₀ L₀ {Γ = Γ}
    (wkD (old ambient)) (wkD (old left)) (wkD (old right)) (varD bound)
  q = operand T L
  Q = domain T L R
  open Scope.At Γ q Q

  operator : J Γ (app (K T L R F) q) (output F L R)
  operator = cast refl (instantiate-weaken (output F L R) q) (appJ (include-old K₁.typed-K) given)

  reduced : J Γ (call T L F q) (output F L R)
  reduced = cast (plug-K T L F q) (instantiate-weaken (output F L R) q) (cut K₁.typed-body)

  guard-forms : J Γ (instantiate H.N.result q) (sort 1)
  guard-forms = cut H.N.result-forms

  guarded : J Γ (app H.K-bad q) (instantiate H.N.result q)
  guarded = appJ (include-old H.K-typed) given

  guarded-reduct : J Γ (instantiate H.N.H q) (instantiate H.N.result q)
  guarded-reduct = cut H.N.H-typed

  module Direct = Scope.Small {Γ = Γ}
    (Scope.Old.appD (varD bound) (wkD (old left)))
    (Scope.Old.appD (varD bound) (wkD (old right)))

  small-result : Direct.Local.J Γ (identity F L) (output F L R)
  small-result = Direct.abstracted
