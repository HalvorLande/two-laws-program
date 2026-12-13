{-# OPTIONS --safe --without-K #-}

module CompositionDependent where

open import Agda.Builtin.Equality using (_≡_; refl)
open import CompositionBridge
open import CompositionClient using
  (here; family; domain; output; arrow; rename-arrow; plug-domain; module Client)
open import LawV2.LambdaUnit.SubstitutionReduction using (instantiate-weaken)

-- The guarded client of composition.rs. With Γ ending in F, the variables
-- of the innermost type in Γ,q,f,v are f=1, q=2, F=3, v=0.
-- The input q is an arbitrary derivation in the mixed calculus. No
-- assertion about parsing receipts or completeness of stock checking.
module Dependent (S : Signature) {W : Set} (Ω : Context W) (T₀ L₀ R₀ : Tm W) where
  open Rules S Ω T₀ L₀ R₀
  module C = Client S Ω T₀ L₀ R₀

  private
    wk-arrow : ∀ {V} {Γ : Context V} {A B X z} →
      D Γ z (arrow A B) → D (extend-context Γ X) (weaken z) (arrow (weaken A) (weaken B))
    wk-arrow {A = A} {B} d = cast refl (rename-arrow free A B) (wkD d)

  module Guard {V : Set} {Γ : Context V} {T L R F q : Tm V}
               (l : D Γ L T) (r : D Γ R T) (p : D Γ F (family T))
               (d : D Γ q (domain T L R)) where
    A = app F L
    B = app F R
    Γf = extend-context Γ (family B)
    Γfv = extend-context Γf (weaken A)
    f : Tm (Lift (Lift V))
    f = var (free bound)
    value = app (weaken (weaken (app q F))) here
    target = app f value

    step : D Γ (app q F) (output F L R)
    step = cast refl (plug-domain L R F) (appD d p)

    value-typed : D Γfv value (weaken (weaken B))
    value-typed = cast refl (instantiate-weaken (weaken (weaken B)) here)
      (appD (wk-arrow (wk-arrow step)) (varD bound))

    target-forms : D Γfv target (sort 0)
    target-forms = appD (varD (free bound)) value-typed

    predicate-forms : D Γ (family B) (sort 1)
    predicate-forms = piD (appD p r) (sortD 0)

    -- H(q) = λf : F(R) → U₀. λv : F(L). λx : f(q F v). x
    H = lam (family B) (lam (weaken A) (lam target here))
    result = pi (family B) (pi (weaken A) (arrow target target))

    result-forms : D Γ result (sort 1)
    result-forms = piD predicate-forms (piD (wkD (appD p l)) (piD target-forms (wkD target-forms)))

    H-typed : D Γ H result
    H-typed = lamD predicate-forms (lamD (wkD (appD p l)) (lamD target-forms (varD bound)))

  module Open {V : Set} {Γ : Context V} {T L R F : Tm V}
              (t : D Γ T (sort 0)) (l : D Γ L T) (r : D Γ R T)
              (p : D Γ F (family T)) where
    Q = domain T L R
    module Base = C.Open t l r p
    module N = Guard (wkD l) (wkD r) (wkD p) Base.bound-q

    Q-forms : D Γ Q (sort 1)
    Q-forms = C.Test.domain-forms t l r p

    K-bad = lam Q N.H
    family-of-results = lam Q N.result

    K-typed : D Γ K-bad (pi Q N.result)
    K-typed = lamD Q-forms N.H-typed

    -- The type-valued client and its application live one level up.
    family-typed : D Γ family-of-results (pi Q (sort 1))
    family-typed = lamD Q-forms N.result-forms

    module Apply {q : Tm V} (d : D Γ q Q) where
      applied-family : D Γ (app family-of-results q) (sort 1)
      applied-family = appD family-typed d

      -- The open-codomain step is a derived cut. Its conclusion is
      -- exactly the substituted type in both judgments below.
      formed : D Γ (instantiate N.result q) (sort 1)
      formed = cut N.result-forms d

      applied : D Γ (app K-bad q) (instantiate N.result q)
      applied = appD K-typed d

      outer-reduct : D Γ (instantiate N.H q) (instantiate N.result q)
      outer-reduct = cut N.H-typed d

  module Authorized {V : Set} {Γ : Context V} {T L R F : Tm V}
                    (t : D Γ T (sort 0)) (l : D Γ L T) (r : D Γ R T)
                    (p : D Γ F (family T))
                    (σ : W → Tm V) (images : Map Ω Γ σ)
                    (et : substitute σ T₀ ≡ T) (el : substitute σ L₀ ≡ L)
                    (er : substitute σ R₀ ≡ R) where
    module A = C.Authorized t l r p σ images et el er
    module O = Open t l r p
    module Mixed = O.Apply A.typed-q
    module G = Guard l r p A.typed-q

    -- For q = λH v. v the computed guard reads f(v). Supply a
    -- separate derivation of this syntax and its result type. This
    -- does not assert a general conversion or normalization theorem.
    converted-v : D G.Γfv here (A.double (app F R))
    converted-v = replaceD A.τ
      (λ x → cast refl (A.twice (Ω x)) (wkD (wkD (images x))))
      (trans (sym (A.twice T₀)) (cong A.double et))
      (trans (sym (A.twice L₀)) (cong A.double el))
      (trans (sym (A.twice R₀)) (cong A.double er))
      (wkD (wkD p)) (varD bound)

    computed = app G.f here
    computed-forms : D G.Γfv computed (sort 0)
    computed-forms = appD (varD (free bound)) converted-v

    computed-result = pi (family G.B) (pi (weaken G.A) (arrow computed computed))
    computed-H = lam (family G.B) (lam (weaken G.A) (lam computed here))

    result-forms : D Γ computed-result (sort 1)
    result-forms = piD G.predicate-forms
      (piD (wkD (appD p l)) (piD computed-forms (wkD computed-forms)))

    H-typed : D Γ computed-H computed-result
    H-typed = lamD G.predicate-forms
      (lamD (wkD (appD p l)) (lamD computed-forms (varD bound)))
