{-# OPTIONS --safe --without-K #-}

module CompositionBridge where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; suc)
open import LawV2.LambdaUnit.TypingJudgment public
open import LawV2.LambdaUnit.SubstitutionReduction
  using (single; instantiate-weaken; beta-contractum-naturality; public-delta-naturality)
open import LawV2.LambdaUnit.SubstitutionTypingV3
  using (TypedSubstitution; typed-image; ContextRenaming; lift-context-renaming;
         weakening-context-renaming; instantiate-renaming; closed-renaming; lifted-entry-equality)

-- An opt-in inference system. Fix ONE public equation L₀ = R₀ : T₀
-- over Ω, granted at every well-typed instance of Ω in this calculus.
-- The parameters describe the scope of this theorem. They do not verify
-- an origin or generate an equation. There is no rule importing arbitrary
-- raw reductions, accepted claims, JSON or changes of signature.
--
-- In addition to the exact LambdaUnit rules, include computation at
-- small arguments of type families, and replacement for the fixed rule.
-- Neither general substitution nor cutting a body is a constructor.
module Rules (S : Signature) {W : Set} (Ω : Context W) (T₀ L₀ R₀ : Tm W) where
  private
    variable
      X Y Z : Set
      Γ : Context X
      Δ : Context Y

  data D : {V : Set} → Context V → Tm V → Tm V → Set₁ where
    sortD : (n : Nat) → D Γ (sort n) (sort (suc n))
    unitD : D Γ unit unit-type
    oneD : D Γ unit-type (sort 0)
    varD : (x : X) → D {X} Γ (var x) (Γ x)
    globalD : ∀ {n e} → lookup-global S n ≡ just e →
      S ⊢ empty-context ∶ closed (declared-type e) ∶ sort (declared-universe e) →
      D Γ (global n) (closed (declared-type e))
    piD : ∀ {A B m n} → D Γ A (sort m) → D (extend-context Γ A) B (sort n) →
      D Γ (pi A B) (sort (m max n))
    lamD : ∀ {A t B n} → D Γ A (sort n) → D (extend-context Γ A) t B →
      D Γ (lam A t) (pi A B)
    appD : ∀ {A B f a} → D Γ f (pi A B) → D Γ a A →
      D Γ (app f a) (instantiate B a)
    foldD : ∀ {A B a d n} → D Γ A (sort 0) → D (extend-context Γ A) B (sort n) →
      D Γ a A → D Γ d (instantiate B a) → D Γ d (app (lam A B) a)
    unfoldD : ∀ {A B a d n} → D Γ A (sort 0) → D (extend-context Γ A) B (sort n) →
      D Γ a A → D Γ d (app (lam A B) a) → D Γ d (instantiate B a)
    replaceD : ∀ {T L R F d} (σ : W → Tm X) →
      ((x : W) → D {X} Γ (σ x) (substitute σ (Ω x))) →
      substitute σ T₀ ≡ T → substitute σ L₀ ≡ L → substitute σ R₀ ≡ R →
      D Γ F (pi T (sort 0)) → D Γ d (app F L) → D Γ d (app F R)

  cast : ∀ {t t′ T T′} → t ≡ t′ → T ≡ T′ → D Γ t T → D Γ t′ T′
  cast refl refl d = d

  old : ∀ {t A} → S ⊢ Γ ∶ t ∶ A → D Γ t A
  old (type-sort n) = sortD n
  old type-unit-type = oneD
  old type-unit = unitD
  old (type-variable x) = varD x
  old (type-global ok ty) = globalD ok ty
  old (type-pi a b) = piD (old a) (old b)
  old (type-lambda a t) = lamD (old a) (old t)
  old (type-application f a) = appD (old f) (old a)

  renameD : ∀ {t A} (ρ : X → Y) → ContextRenaming Γ Δ ρ →
    D Γ t A → D Δ (rename ρ t) (rename ρ A)
  renameD ρ h (sortD n) = sortD n
  renameD ρ h oneD = oneD
  renameD ρ h unitD = unitD
  renameD ρ h (varD x) = cast refl (h x) (varD (ρ x))
  renameD ρ h (globalD {e = e} ok ty) =
    cast refl (sym (closed-renaming ρ (declared-type e))) (globalD ok ty)
  renameD ρ h (piD a b) = piD (renameD ρ h a)
    (renameD (lift-map ρ) (lift-context-renaming ρ h _) b)
  renameD ρ h (lamD a b) = lamD (renameD ρ h a)
    (renameD (lift-map ρ) (lift-context-renaming ρ h _) b)
  renameD ρ h (appD {B = B} f a) =
    cast refl (sym (instantiate-renaming ρ B _)) (appD (renameD ρ h f) (renameD ρ h a))
  renameD ρ h (foldD {B = B} a b t d) =
    foldD (renameD ρ h a) (renameD (lift-map ρ) (lift-context-renaming ρ h _) b)
      (renameD ρ h t) (cast refl (instantiate-renaming ρ B _) (renameD ρ h d))
  renameD ρ h (unfoldD {B = B} a b t d) =
    cast refl (sym (instantiate-renaming ρ B _))
      (unfoldD (renameD ρ h a) (renameD (lift-map ρ) (lift-context-renaming ρ h _) b)
        (renameD ρ h t) (renameD ρ h d))
  renameD ρ h (replaceD σ typed et el er f d) =
    replaceD (λ x → rename ρ (σ x))
      (λ x → cast refl (renaming-after-substitution σ ρ (Ω x)) (renameD ρ h (typed x)))
      (trans (sym (renaming-after-substitution σ ρ T₀)) (cong (rename ρ) et))
      (trans (sym (renaming-after-substitution σ ρ L₀)) (cong (rename ρ) el))
      (trans (sym (renaming-after-substitution σ ρ R₀)) (cong (rename ρ) er))
      (renameD ρ h f) (renameD ρ h d)

  wkD : ∀ {A t T} → D Γ t T → D (extend-context Γ A) (weaken t) (weaken T)
  wkD {Γ = Γ} {A = A} = renameD free (weakening-context-renaming Γ A)

  -- Images may themselves be mixed derivations. This matters for the
  -- rule that forms the type of a result depending on the operand.
  Map : Context X → Context Y → (X → Tm Y) → Set₁
  Map α δ σ = ∀ x → D δ (σ x) (substitute σ (α x))

  liftD : ∀ {σ} → Map Γ Δ σ → (A : _) →
          Map (extend-context Γ A) (extend-context Δ (substitute σ A)) (lift-substitution σ)
  liftD {σ = σ} ok A bound = cast refl (lifted-entry-equality σ A) (varD bound)
  liftD {Γ = Γ} {σ = σ} ok A (free x) =
    cast refl (lifted-entry-equality σ (Γ x)) (wkD (ok x))

  reindex : ∀ {t A σ} → Map Γ Δ σ → D Γ t A → D Δ (substitute σ t) (substitute σ A)
  reindex h (sortD n) = sortD n
  reindex h oneD = oneD
  reindex h unitD = unitD
  reindex h (varD x) = h x
  reindex {σ = σ} h (globalD {e = e} ok ty) =
    cast refl (sym (public-delta-naturality σ (declared-type e))) (globalD ok ty)
  reindex h (piD a b) = piD (reindex h a) (reindex (liftD h _) b)
  reindex h (lamD a t) = lamD (reindex h a) (reindex (liftD h _) t)
  reindex {σ = σ} h (appD {B = B} f a) =
    cast refl (sym (beta-contractum-naturality σ B _)) (appD (reindex h f) (reindex h a))
  reindex {σ = σ} h (foldD {B = B} a b t d) =
    foldD (reindex h a) (reindex (liftD h _) b)
      (reindex h t) (cast refl (beta-contractum-naturality σ B _) (reindex h d))
  reindex {σ = σ} h (unfoldD {B = B} a b t d) =
    cast refl (sym (beta-contractum-naturality σ B _))
      (unfoldD (reindex h a) (reindex (liftD h _) b) (reindex h t) (reindex h d))
  reindex {σ = τ} h (replaceD σ typed et el er f d) =
    replaceD (σ then τ)
      (λ x → cast refl (substitution-composition σ τ (Ω x)) (reindex h (typed x)))
      (trans (sym (substitution-composition σ τ T₀)) (cong (substitute τ) et))
      (trans (sym (substitution-composition σ τ L₀)) (cong (substitute τ) el))
      (trans (sym (substitution-composition σ τ R₀)) (cong (substitute τ) er))
      (reindex h f) (reindex h d)

  graph : ∀ {A a} → D Γ a A → Map (extend-context Γ A) Γ (single a)
  graph {A = A} {a} d bound = cast refl (sym (instantiate-weaken A a)) d
  graph {Γ = Γ} {a = a} d (free x) = cast refl (sym (instantiate-weaken (Γ x) a)) (varD x)

  cut : ∀ {A t B a} → D (extend-context Γ A) t B → D Γ a A →
        D Γ (instantiate t a) (instantiate B a)
  cut body arg = reindex (graph arg) body

  stockMap : ∀ {σ} → TypedSubstitution S Γ Δ σ → Map Γ Δ σ
  stockMap h x = old (typed-image h x)

  compose : ∀ {Θ : Context Z} {σ τ} → Map Γ Δ σ → Map Δ Θ τ → Map Γ Θ (σ then τ)
  compose {Γ = Γ} {σ = σ} {τ} h k x =
    cast refl (substitution-composition σ τ (Γ x)) (reindex k (h x))

  -- The two conclusions of the open profile. This accepts a neutral f.
  -- The literal stock premises here use LambdaUnit's exact judgment.
  module Use {X : Set} {Γ : Context X} {A f B a n}
             (function : S ⊢ Γ ∶ f ∶ pi A B)
             (codomain : S ⊢ extend-context Γ A ∶ B ∶ sort n)
             (argument : D Γ a A) where
    formed : D Γ (instantiate B a) (sort n)
    formed = cut (old codomain) argument

    applied : D Γ (app f a) (instantiate B a)
    applied = appD (old function) argument
