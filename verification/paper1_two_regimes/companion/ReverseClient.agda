{-# OPTIONS --safe --without-K #-}

module ReverseClient where

open import LawV2.LambdaUnit.SubstitutionReduction using (Step; beta-step; substitution-step)
open import CompositionBridge
open import CompositionClient using (here; module Example)
import RoutesClient as U

open Example using (S; Ω; T₀; L₀; R₀; Γ; F; T)
open Rules S Ω T₀ L₀ R₀

A = app F U.middle
B = app F U.b
q = pi (app (weaken F) here) (weaken (weaken A))
i = lam A here

domain : D Γ A (sort 0)
domain = appD U.f-typed U.middle-typed

predicate : D (extend-context Γ T) q (sort 0)
predicate = piD (appD (wkD U.f-typed) (varD bound)) (wkD (wkD domain))

-- The sole use of replacement in constructing the inverse is forward.
launch : D Γ i (app (lam T q) U.middle)
launch = foldD U.t-formed predicate U.middle-typed (lamD domain (varD bound))

back : D Γ i (pi B (weaken A))
back = unfoldD U.t-formed predicate U.b-typed
  (U.step U.p-typed U.b-typed (lamD U.t-formed predicate) launch)

ΔA = extend-context Γ A
ΔB = extend-context Γ B
call = app (weaken i) here

forward : D ΔA here (weaken B)
forward = U.step (wkD U.p-typed) (wkD U.b-typed) (wkD U.f-typed) (varD bound)

reverse : D ΔB call (weaken A)
reverse = appD (wkD back) (varD bound)

back-after-forward : D ΔA call (weaken A)
back-after-forward = appD (wkD back) forward

forward-after-back : D ΔB call (weaken B)
forward-after-back = U.step (wkD U.p-typed) (wkD U.b-typed) (wkD U.f-typed) reverse

-- Both calls have the same ordinary beta reduct, typed at the
-- starting slot. No rule of subject reduction at a converted type.
reduct : Step call here
reduct = beta-step (weaken A) here here

start-A : D ΔA here (weaken A)
start-A = varD bound

start-B : D ΔB here (weaken B)
start-B = varD bound

-- Preserve the typed start, typed composite and raw reduction together.
record Trip {X : Set} (Ξ : Context X) (t u C : Tm X) : Set₁ where
  constructor trip
  field
    composite : D Ξ t C
    computes : Step t u
    original : D Ξ u C

along : ∀ {X Y : Set} {Ξ : Context X} {Θ : Context Y} {σ : X → Tm Y}
          {t u C} → Map Ξ Θ σ → Trip Ξ t u C →
          Trip Θ (substitute σ t) (substitute σ u) (substitute σ C)
along {σ = σ} h (trip dt s du) =
  trip (reindex h dt) (substitution-step σ s) (reindex h du)

left-trip : Trip ΔA call here (weaken A)
left-trip = trip back-after-forward reduct start-A

right-trip : Trip ΔB call here (weaken B)
right-trip = trip forward-after-back reduct start-B
