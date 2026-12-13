{-# OPTIONS --safe --without-K #-}

module CompositionClient where

open import Agda.Builtin.Equality using (_≡_; refl)
open import CompositionBridge
open import LawV2.LambdaUnit.SubstitutionReduction
  using (single; instantiate-weaken; Step; beta-step; transport-step;
         apply-function-congruence-step)
open import LawV2.LambdaUnit.SubstitutionTypingV3 using (lifted-entry-equality)

-- One fixed public equation under the mixed rules. In the motivating
-- instance T = P(*), L = r(P,b,*) and R = b. Neither a second comparison
-- nor a conversion rule for arbitrary applications is assumed here.
private
  variable X Y : Set

here : Tm (Lift X)
here = var bound

arrow : Tm X → Tm X → Tm X
arrow A B = pi A (weaken B)

family : Tm X → Tm X
family T = pi T (sort 0)

at : Tm X → Tm (Lift X)
at x = app here (weaken x)

domain : Tm X → Tm X → Tm X → Tm X
domain T L R = pi (family T) (arrow (at L) (at R))

operand : Tm X → Tm X → Tm X
operand T L = lam (family T) (lam (at L) here)

G-body : Tm X → Tm X → Tm (Lift X)
G-body F L = arrow (weaken (app F L)) (app (weaken F) here)

G : Tm X → Tm X → Tm X → Tm X
G T L F = lam T (G-body F L)

identity : Tm X → Tm X → Tm X
identity F L = lam (app F L) here

output : Tm X → Tm X → Tm X → Tm X
output F L R = arrow (app F L) (app F R)

body : Tm X → Tm X → Tm X → Tm (Lift X)
body T L F = app (app here (weaken (G T L F))) (weaken (identity F L))

K : Tm X → Tm X → Tm X → Tm X → Tm X
K T L R F = lam (domain T L R) (body T L F)

call : Tm X → Tm X → Tm X → Tm X → Tm X
call T L F q = app (app q (G T L F)) (identity F L)

module _ where
  under : (ρ : X → Y) (t : Tm X) →
    rename (lift-map ρ) (weaken t) ≡ weaken (rename ρ t)
  under ρ t = trans (rename-composition free (lift-map ρ) t)
                    (sym (rename-composition ρ free t))

  rename-arrow : (ρ : X → Y) (A B : Tm X) →
    rename ρ (arrow A B) ≡ arrow (rename ρ A) (rename ρ B)
  rename-arrow ρ A B = cong (pi _) (under ρ B)

  rename-domain : (ρ : X → Y) (T L R : Tm X) →
    rename ρ (domain T L R) ≡ domain (rename ρ T) (rename ρ L) (rename ρ R)
  rename-domain ρ T L R = cong (pi _)
    (trans (rename-arrow (lift-map ρ) (at L) (at R))
      (cong₂ arrow (cong (app here) (under ρ L)) (cong (app here) (under ρ R))))

  rename-G : (ρ : X → Y) (T L F : Tm X) →
    rename ρ (G T L F) ≡ G (rename ρ T) (rename ρ L) (rename ρ F)
  rename-G ρ T L F = cong (lam _)
    (trans (rename-arrow (lift-map ρ) (weaken (app F L)) (app (weaken F) here))
      (cong₂ arrow (under ρ (app F L)) (cong₂ app (under ρ F) refl)))

  plug-arrow : (A B : Tm (Lift X)) (a : Tm X) →
    instantiate (arrow A B) a ≡ arrow (instantiate A a) (instantiate B a)
  plug-arrow A B a = cong (pi _) (sym (lifted-entry-equality (single a) B))

  plug-domain : (L R D : Tm X) →
    instantiate (arrow (at L) (at R)) D ≡ output D L R
  plug-domain L R D = trans (plug-arrow (at L) (at R) D)
    (cong₂ arrow (cong (app D) (instantiate-weaken L D))
                 (cong (app D) (instantiate-weaken R D)))

  plug-G : (F L x : Tm X) → instantiate (G-body F L) x ≡ output F L x
  plug-G F L x = trans (plug-arrow (weaken (app F L)) (app (weaken F) here) x)
    (cong₂ arrow (instantiate-weaken (app F L) x)
                 (cong₂ app (instantiate-weaken F x) refl))

  plug-K : (T L F q : Tm X) → instantiate (body T L F) q ≡ call T L F q
  plug-K T L F q = cong₂ app
    (cong (app q) (instantiate-weaken (G T L F) q))
    (instantiate-weaken (identity F L) q)

module Client (S : Signature) {W : Set} (Ω : Context W) (T₀ L₀ R₀ : Tm W) where
  open Rules S Ω T₀ L₀ R₀

  -- A plain application of a comparison variable. No invocation of
  -- replaceD is needed to build the client from these open premises.
  module Test {V : Set} {Γ : Context V} {T L R F : Tm V}
              (t : D Γ T (sort 0)) (l : D Γ L T) (r : D Γ R T)
              (f : D Γ F (family T)) where

    family-forms : D Γ (family T) (sort 1)
    family-forms = piD t (sortD 0)

    at-forms : ∀ {x} → D Γ x T → D (extend-context Γ (family T)) (at x) (sort 0)
    at-forms d = appD (varD bound) (wkD d)

    domain-forms : D Γ (domain T L R) (sort 1)
    domain-forms = piD family-forms (piD (at-forms l) (wkD (at-forms r)))

    output-forms : D Γ (output F L R) (sort 0)
    output-forms = piD (appD f l) (wkD (appD f r))

    body-forms : D (extend-context Γ T) (G-body F L) (sort 0)
    body-forms = piD (wkD (appD f l)) (wkD (appD (wkD f) (varD bound)))

    family-term : D Γ (G T L F) (family T)
    family-term = lamD t body-forms

    start : D Γ (identity F L) (app (G T L F) L)
    start = foldD t body-forms l
      (cast refl (sym (plug-G F L L)) (lamD (appD f l) (varD bound)))

    -- The two inner eliminations. Their conversions need only ordinary
    -- computation for a small argument of a type family.
    run : ∀ {q} → D Γ q (domain T L R) → D Γ (call T L F q) (output F L R)
    run {q} d = cast refl (plug-G F L R) (unfoldD t body-forms r finish)
      where
      g = G T L F
      partial : D Γ (app q g) (output g L R)
      partial = cast refl (plug-domain L R g) (appD d family-term)
      finish : D Γ (call T L F q) (app g R)
      finish = cast refl (instantiate-weaken (app g R) (identity F L))
        (appD partial start)

  module Open {V : Set} {Γ : Context V} {T L R F : Tm V}
              (t : D Γ T (sort 0)) (l : D Γ L T) (r : D Γ R T)
              (f : D Γ F (family T)) where
    module Base = Test t l r f
    A = domain T L R
    Δ = extend-context Γ A
    module Var = Test {Γ = Δ} (wkD t) (wkD l) (wkD r) (wkD f)

    bound-q : D Δ here (domain (weaken T) (weaken L) (weaken R))
    bound-q = cast refl (rename-domain free T L R) (varD bound)

    typed-body : D Δ (body T L F) (weaken (output F L R))
    typed-body = cast (cong₂ app (cong (app here) (sym (rename-G free T L F))) refl)
                      (sym (rename-arrow free (app F L) (app F R))) (Var.run bound-q)

    typed-K : D Γ (K T L R F) (arrow A (output F L R))
    typed-K = lamD Base.domain-forms typed-body

    apply : ∀ {q} → D Γ q A → D Γ (app (K T L R F) q) (output F L R)
    apply {q} d = cast refl (instantiate-weaken (output F L R) q) (appD typed-K d)

    -- The outer β step is justified by admissible cut. It does not
    -- require a primitive reduction or conversion rule at the large A.
    beta : ∀ {q} → D Γ q A → D Γ (call T L F q) (output F L R)
    beta {q} d = cast (plug-K T L F q) (instantiate-weaken (output F L R) q)
      (cut typed-body d)

  module Authorized {V : Set} {Γ : Context V} {T L R F : Tm V}
              (t : D Γ T (sort 0)) (l : D Γ L T) (r : D Γ R T)
              (f : D Γ F (family T))
              (σ : W → Tm V) (images : Map Ω Γ σ)
              (et : substitute σ T₀ ≡ T) (el : substitute σ L₀ ≡ L)
              (er : substitute σ R₀ ≡ R) where
    module Base = Test t l r f
    module O = Open t l r f

    -- Introduce the fresh predicate H, then v : H L. Only this
    -- occurrence of v needs the public equation to type the operand.
    Δ₁ = extend-context Γ (family T)
    Δ₂ = extend-context Δ₁ (at L)
    double : Tm V → Tm (Lift (Lift V))
    double x = weaken (weaken x)
    τ : W → Tm (Lift (Lift V))
    τ x = double (σ x)

    twice : ∀ z → double (substitute σ z) ≡ substitute τ z
    twice z = trans (cong weaken (renaming-after-substitution σ free z))
      (renaming-after-substitution (λ x → weaken (σ x)) free z)

    points : Map Ω Δ₂ τ
    points x = cast refl (twice (Ω x)) (wkD (wkD (images x)))

    fresh-predicate : D Δ₂ (weaken here) (family (double T))
    fresh-predicate = wkD (varD {Γ = Δ₁} bound)

    converted : D Δ₂ here (weaken (at R))
    converted = replaceD τ points
      (trans (sym (twice T₀)) (cong double et))
      (trans (sym (twice L₀)) (cong double el))
      (trans (sym (twice R₀)) (cong double er))
      fresh-predicate (varD bound)

    typed-q : D Γ (operand T L) (domain T L R)
    typed-q = lamD Base.family-forms (lamD (Base.at-forms l) converted)

    application : D Γ (app (K T L R F) (operand T L)) (output F L R)
    application = O.apply typed-q

    reduct : D Γ (call T L F (operand T L)) (output F L R)
    reduct = O.beta typed-q

    -- Continue through both inner redexes. Specialize the original
    -- converted variable under its binder. No second equation is needed.
    g = G T L F
    i = identity F L
    middle = app (lam (app g L) here) i

    private
      specialize : ∀ {A B C E : Tm V} → A ≡ B → C ≡ E →
        D (extend-context Γ A) here (weaken C) →
        D (extend-context Γ B) here (weaken E)
      specialize refl refl d = d

    specialized : D (extend-context Γ (app g L)) here (weaken (app g R))
    specialized = specialize (cong (app g) (instantiate-weaken L g))
      (cong (app g) (instantiate-weaken R g))
      (cast refl (sym (lifted-entry-equality (single g) (at R)))
        (reindex (liftD (graph Base.family-term) (at L)) converted))

    private
      finish : ∀ {d} → D Γ d (instantiate (weaken (app g R)) i) →
        D Γ d (output F L R)
      finish d = cast refl (plug-G F L R) (unfoldD t Base.body-forms r
        (cast refl (instantiate-weaken (app g R) i) d))

    intermediate : D Γ middle (output F L R)
    intermediate = finish (appD (lamD (appD Base.family-term l) specialized) Base.start)

    result : D Γ (identity F L) (output F L R)
    result = finish (cut specialized Base.start)

    -- These are positioned β steps in the pinned raw relation.
    -- The four typings above are established independently of Step.
    outer-step : Step (app (K T L R F) (operand T L)) (call T L F (operand T L))
    outer-step = transport-step refl (plug-K T L F (operand T L))
      (beta-step (domain T L R) (body T L F) (operand T L))

    predicate-step : Step (call T L F (operand T L)) middle
    predicate-step = apply-function-congruence-step i
      (transport-step refl (cong (λ x → lam (app g x) here) (instantiate-weaken L g))
        (beta-step (family T) (lam (at L) here) g))

    argument-step : Step middle i
    argument-step = beta-step (app g L) here i

-- Instantiate the client on the exact open telescope of composition.rs.
-- The sole head is named 0 in this representation. Its declaration and
-- the two endpoints are derivable in the original calculus. Equating
-- those endpoints is precisely the extra premise built into Rules.
module Example where
  open import Agda.Builtin.Nat using (Nat; zero; suc)
  head-type : Tm Empty
  head-type = pi (family unit-type)
    (pi (app here unit) (pi unit-type (app (var (free (free bound))) here)))

  lookup : Nat → Maybe GlobalDeclaration
  lookup zero = just (declaration head-type 1)
  lookup (suc _) = nothing
  S = signature lookup

  declaration-forms : S ⊢ empty-context ∶ closed head-type ∶ sort 1
  declaration-forms = type-pi (type-pi type-unit-type (type-sort 0))
    (type-pi (type-application (type-variable bound) type-unit)
      (type-pi type-unit-type
        (type-application (type-variable (free (free bound))) (type-variable bound))))

  signature-ok : WellFormedSignature S
  signature-ok zero _ refl = declaration-forms
  signature-ok (suc _) _ ()

  W = Lift (Lift Empty)
  Ω : Context W
  Ω = extend-context (extend-context empty-context (family unit-type)) (app here unit)
  P : Tm W
  P = var (free bound)
  T₀ = app P unit
  R₀ : Tm W
  R₀ = here
  L₀ = app (app (app (global 0) P) R₀) unit

  source-ok : WellFormedContext S Ω
  source-ok bound = type-formation 0 (type-application (type-variable (free bound)) type-unit)
  source-ok (free bound) = type-formation 1 (type-pi type-unit-type (type-sort 0))
  source-ok (free (free ()))

  ambient : S ⊢ Ω ∶ T₀ ∶ sort 0
  ambient = type-application (type-variable (free bound)) type-unit
  left : S ⊢ Ω ∶ L₀ ∶ T₀
  left = type-application
    (type-application
      (type-application (type-global {identifier = 0} refl declaration-forms)
        (type-variable (free bound))) (type-variable bound)) type-unit
  right : S ⊢ Ω ∶ R₀ ∶ T₀
  right = type-variable bound

  Γ = extend-context Ω (family T₀)
  target-ok : WellFormedContext S Γ
  target-ok bound = type-formation 1 (type-pi
    (type-application (type-variable (free (free bound))) type-unit) (type-sort 0))
  target-ok (free bound) = type-formation 0
    (type-application (type-variable (free (free bound))) type-unit)
  target-ok (free (free bound)) = type-formation 1 (type-pi type-unit-type (type-sort 0))
  target-ok (free (free (free ())))

  open Rules S Ω T₀ L₀ R₀
  σ : W → Tm (Lift W)
  σ x = var (free x)
  images : Map Ω Γ σ
  images bound = varD (free bound)
  images (free bound) = varD (free (free bound))
  images (free (free ()))

  module Run = Client.Authorized S Ω T₀ L₀ R₀ {Γ = Γ}
    (wkD (old ambient)) (wkD (old left)) (wkD (old right)) (varD bound)
    σ images refl refl refl

  -- This negative is specific to the literal LambdaUnit judgment.
  -- It says nothing about a separate checker with additional conversion.
  T = weaken T₀
  L = weaken L₀
  R = weaken R₀
  F : Tm (Lift W)
  F = here

  original-id : S ⊢ Γ ∶ identity F L ∶ output F L L
  original-id = type-lambda (type-application (type-variable bound) raised-left)
    (type-variable bound)
    where
    raised-left : S ⊢ Γ ∶ L ∶ T
    raised-left = type-application
      (type-application
        (type-application (type-global {identifier = 0} refl declaration-forms)
          (type-variable (free (free bound)))) (type-variable (free bound))) type-unit

  no-original-q : S ⊢ Γ ∶ operand T L ∶ domain T L R → Empty
  no-original-q (type-lambda _ (type-lambda _ ()))

  no-original-result : S ⊢ Γ ∶ identity F L ∶ output F L R → Empty
  no-original-result (type-lambda _ ())

-- Negative control retaining both type-family β directions and every
-- instance of a reflexive public equation. A β fold can obscure a Pi
-- or a variable-headed application. An unfold can only undo such a fold
-- along the type history of these particular terms.
module Reflexive (S : Signature) {W : Set} (Ω : Context W) (T₀ L₀ : Tm W) where
  open Rules S Ω T₀ L₀ L₀
  private
    variable
      V : Set
      Γ : Context V

    data Head {V : Set} : Tm V → Tm V → Set where
      product : ∀ {A B} → Head (pi A B) (pi A B)
      neutral : ∀ {x a} → Head (app (var x) a) (app (var x) a)
      wrap : ∀ {A B a U} → Head (instantiate B a) U → Head (app (lam A B) a) U

    unwrap : ∀ {A B a U} → Head {V} (app (lam A B) a) U → Head (instantiate B a) U
    unwrap (wrap h) = h

    data Lambda {V : Set} (Γ : Context V) (A : Tm V) (b : Tm (Lift V)) : Tm V → Set₁ where
      intro : ∀ {U B} → D (extend-context Γ A) b B → Head U (pi A B) → Lambda Γ A b U

    trace : ∀ {A b U} → D Γ (lam A b) U → Lambda Γ A b U
    trace (lamD _ d) = intro d product
    trace (foldD _ _ _ d) with trace d
    ... | intro e h = intro e (wrap h)
    trace (unfoldD _ _ _ d) with trace d
    ... | intro e h = intro e (unwrap h)
    trace (replaceD _ _ _ refl refl _ d) = trace d

    product-eq : ∀ {A B U} → Head {V} (pi A B) U → U ≡ pi A B
    product-eq product = refl

    body-eq : ∀ {A B C E} → pi {V} A B ≡ pi C E → B ≡ E
    body-eq refl = refl

    peel : ∀ {A b B} → D Γ (lam A b) (pi A B) → D (extend-context Γ A) b B
    peel d with trace d
    ... | intro e h = cast refl (body-eq (product-eq h)) e

    variable-trace : ∀ {x U} → D Γ (var x) U → Head (Γ x) (Γ x) → Head U (Γ x)
    variable-trace (varD _) h = h
    variable-trace (foldD _ _ _ d) h = wrap (variable-trace d h)
    variable-trace (unfoldD _ _ _ d) h = unwrap (variable-trace d h)
    variable-trace (replaceD _ _ _ refl refl _ d) h = variable-trace d h

    argument-eq : ∀ {x y a b} → Head {V} (app (var x) b) (app (var y) a) → a ≡ b
    argument-eq neutral = refl

    lower : ∀ {a b : Tm V} → weaken a ≡ weaken b → a ≡ b
    lower {a = a} {b} p = trans (sym (instantiate-weaken a unit))
      (trans (cong (λ z → instantiate z unit) p) (instantiate-weaken b unit))

  q-requires-coincidence : ∀ {T L R} → D Γ (operand T L) (domain T L R) → L ≡ R
  q-requires-coincidence d = lower (lower (argument-eq (variable-trace (peel (peel d)) neutral)))

  id-requires-coincidence : ∀ {x L R} →
    D Γ (identity (var x) L) (output (var x) L R) → L ≡ R
  id-requires-coincidence d = lower (argument-eq (variable-trace (peel d) neutral))

module Control where
  open Example
  open Rules S Ω T₀ L₀ L₀
  open Reflexive S Ω T₀ L₀

  distinct : L ≡ R → Empty
  distinct ()

  no-q : D Γ (operand T L) (domain T L R) → Empty
  no-q d = distinct (q-requires-coincidence d)

  no-result : D Γ (identity F L) (output F L R) → Empty
  no-result d = distinct (id-requires-coincidence d)
