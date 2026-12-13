{-# OPTIONS --safe --without-K #-}

module HandoffClient where

-- Literal LambdaUnit backend. The fixed signature must still be available
-- to the receiver. The global head and its type are already installed.
-- No premise that a section is itself a public CRP expression is used or
-- proved. No equality of an opaque call and its seed is inferred here.
open import Agda.Builtin.Equality using (_≡_; refl)
open import CompositionBridge using (module Rules)
open import CompositionClient using (module Example; family; here)
open import LawV2.LambdaUnit.TypingJudgment
open import LawV2.LambdaUnit.SubstitutionReduction using (single; instantiate-weaken)
open import LawV2.LambdaUnit.SubstitutionTypingV3
  using (TypedSubstitution; typed-substitution; typed-image; substitution-typing;
         transport-type; weakening-typing; compose-typed-substitutions;
         lift-typed-substitution; lifted-entry-equality; typed-substitution-associativity)

open Example using (S; W; Ω; P; R₀; L₀; T₀; declaration-forms; source-ok)

private
  variable V Y : Set

-- Ω = (P : Unit → U₀, b : P(*)). The third variable in Ports stands
-- for the result that a client might have expected to receive directly.
Section : Tm V → Tm V
Section p = pi unit-type (app (weaken p) here)

build : Tm V → Tm V → Tm V
build p b = app (app (global 0) p) b

f = build P R₀
B = Section P
Ports = extend-context Ω B

B-forms : S ⊢ Ω ∶ B ∶ sort 0
B-forms = type-pi type-unit-type
  (type-application (type-variable (free (free bound))) (type-variable bound))

ports-ok : WellFormedContext S Ports
ports-ok bound = type-formation 0 (weakening-typing B-forms)
ports-ok (free x) with source-ok x
... | type-formation n d = type-formation n (weakening-typing d)

f-typed : S ⊢ Ω ∶ f ∶ B
f-typed = type-application
  (type-application (type-global {identifier = 0} refl declaration-forms)
    (type-variable (free bound))) (type-variable bound)

-- Early route. Fill f once in the original telescope, before receiving
-- any of the future input maps.
fill : TypedSubstitution S Ports Ω (single f)
fill = typed-substitution images
  where
  images : (x : Lift W) → S ⊢ Ω ∶ single f x ∶ substitute (single f) (Ports x)
  images bound = transport-type (sym (instantiate-weaken B f)) f-typed
  images (free x) = transport-type (sym (instantiate-weaken (Ω x) f)) (type-variable x)

early : ∀ {t A} → S ⊢ Ports ∶ t ∶ A → S ⊢ Ω ∶ instantiate t f ∶ instantiate A f
early = substitution-typing fill

-- A retained pair of typed inputs is exactly the information needed
-- to construct an Ω-assignment. It need not reproduce the old syntax
-- of P and b before reindexing, and it may be open in the receiver.
inputs : Tm V → Tm V → W → Tm V
inputs p b bound = b
inputs p b (free bound) = p
inputs p b (free (free ()))

from-inputs : {Δ : Context V} {p b : Tm V} →
  S ⊢ Δ ∶ p ∶ family unit-type → S ⊢ Δ ∶ b ∶ app p unit →
  TypedSubstitution S Ω Δ (inputs p b)
from-inputs {Δ = Δ} {p} {b} dp db = typed-substitution images
  where
  images : (x : W) → S ⊢ Δ ∶ inputs p b x ∶ substitute (inputs p b) (Ω x)
  images bound = db
  images (free bound) = dp
  images (free (free ()))

-- This receiver has only a well-formed motive and a delivered section.
-- It can use the latter at the constructor without already having b.
module Project {V : Set} {Δ : Context V} {p : Tm V}
               (motive : S ⊢ Δ ∶ p ∶ family unit-type) where
  -- A section can be used at any well-typed late argument.
  evaluate : ∀ {s z} → S ⊢ Δ ∶ s ∶ Section p → S ⊢ Δ ∶ z ∶ unit-type →
             S ⊢ Δ ∶ app s z ∶ app p z
  evaluate {z = z} ds dz = transport-type (cong (λ t → app t z) (instantiate-weaken p z))
    (type-application ds dz)

  point : ∀ {s} → S ⊢ Δ ∶ s ∶ Section p → S ⊢ Δ ∶ app s unit ∶ app p unit
  point ds = evaluate ds type-unit

  -- Projecting a received section yields a new well-typed pair.
  -- Its second coordinate is the call at *, before any conversion.
  from-section : ∀ {s} → S ⊢ Δ ∶ s ∶ Section p →
    TypedSubstitution S Ω Δ (inputs p (app s unit))
  from-section ds = from-inputs motive (point ds)

-- This construction runs after the handoff, for every typed map σ.
-- No section argument, private bearer or prior result is supplied.
module At {V : Set} {Δ : Context V} {σ : W → Tm V}
          (h : TypedSubstitution S Ω Δ σ) where
  p = σ (free bound)
  b = σ bound
  rebuilt = build p b

  motive : S ⊢ Δ ∶ p ∶ family unit-type
  motive = typed-image h (free bound)

  seed : S ⊢ Δ ∶ b ∶ app p unit
  seed = typed-image h bound

  section : S ⊢ Δ ∶ rebuilt ∶ Section p
  section = substitution-typing h f-typed

  -- Actual images are the two retained inputs and the local rebuild.
  supply : Lift W → Tm V
  supply bound = rebuilt
  supply (free x) = σ x

  route : (single f then σ) ≗ supply
  route bound = refl
  route (free x) = refl

  serve : TypedSubstitution S Ports Δ supply
  serve = typed-substitution images
    where
    images : (x : Lift W) → S ⊢ Δ ∶ supply x ∶ substitute supply (Ports x)
    images bound = transport-type (sym (substitution-after-renaming free supply B)) section
    images (free x) = transport-type (sym (substitution-after-renaming free supply (Ω x)))
      (typed-image h x)

  -- Applies to both term and type, also for an open dependent type.
  same : (u : Tm (Lift W)) → substitute σ (instantiate u f) ≡ substitute supply u
  same u = trans (substitution-composition (single f) σ u) (substitute-cong route u)

  prior : ∀ {t A} → S ⊢ Ports ∶ t ∶ A →
          S ⊢ Δ ∶ substitute σ (instantiate t f) ∶ substitute σ (instantiate A f)
  prior d = substitution-typing h (early d)

  local : ∀ {t A} → S ⊢ Ports ∶ t ∶ A →
          S ⊢ Δ ∶ substitute supply t ∶ substitute supply A
  local = substitution-typing serve

  open Project motive public

  left : S ⊢ Δ ∶ substitute σ L₀ ∶ substitute σ T₀
  left = point section

  right : S ⊢ Δ ∶ substitute σ R₀ ∶ substitute σ T₀
  right = seed

  -- A later change of context again gives the same syntax as going
  -- directly to the final context and then rebuilding there.
  module Further {Y : Set} {Θ : Context Y} {τ : V → Tm Y}
                 (k : TypedSubstitution S Δ Θ τ) where
    final = compose-typed-substitutions h k
    staged = compose-typed-substitutions serve k
    direct = compose-typed-substitutions fill final

    routes : (supply then τ) ≗ (single f then (σ then τ))
    routes x = trans (cong (substitute τ) (sym (route x)))
      (typed-substitution-associativity fill h k x)

    agree : (u : Tm (Lift W)) →
      substitute τ (substitute supply u) ≡ substitute (single f then (σ then τ)) u
    agree u = trans (substitution-composition supply τ u) (substitute-cong routes u)

  -- A fresh local variable can itself have a type depending on f.
  -- Supply the usual formation evidence when using this as a context.
  module Fresh (C : Tm (Lift W)) where
    Users = extend-context Ports C
    prior-context = extend-context Δ (substitute σ (instantiate C f))
    local-context = extend-context Δ (substitute supply C)

    contexts : prior-context ≡ local-context
    contexts = cong (extend-context Δ) (same C)

    before : ∀ {t A} → S ⊢ Users ∶ t ∶ A →
      S ⊢ prior-context
        ∶ substitute (lift-substitution σ) (substitute (lift-substitution (single f)) t)
        ∶ substitute (lift-substitution σ) (substitute (lift-substitution (single f)) A)
    before d = substitution-typing (lift-typed-substitution h (instantiate C f))
      (substitution-typing (lift-typed-substitution fill C) d)

    after : ∀ {t A} → S ⊢ Users ∶ t ∶ A →
      S ⊢ local-context
        ∶ substitute (lift-substitution supply) t
        ∶ substitute (lift-substitution supply) A
    after = substitution-typing (lift-typed-substitution serve C)

    images : (lift-substitution (single f) then lift-substitution σ) ≗ lift-substitution supply
    images bound = refl
    images (free x) = trans (sym (lifted-entry-equality σ (single f x))) (cong weaken (route x))

    agree : (u : Tm (Lift (Lift W))) →
      substitute (lift-substitution σ) (substitute (lift-substitution (single f)) u)
      ≡ substitute (lift-substitution supply) u
    agree u = trans (substitution-composition (lift-substitution (single f)) (lift-substitution σ) u)
      (substitute-cong images u)

  module FreshUnit = Fresh unit-type

  -- The specific client f(z) at a new z : Unit. The local receiver
  -- can use this even before choosing a concrete value for z.
  client : S ⊢ FreshUnit.Users ∶ app (var (free bound)) here ∶ app (weaken (weaken P)) here
  client = type-application (type-variable (free bound)) (type-variable bound)

  fresh : S ⊢ extend-context Δ unit-type
    ∶ app (weaken rebuilt) here ∶ app (weaken p) here
  fresh = FreshUnit.after client

  -- Conditional on the single fixed equation schema of CompositionBridge.
  -- At the exact stock-typed images h, replacement transports any old
  -- evidence through the readout. The computation license is an extra
  -- premise, never a consequence of the typed declaration alone.
  module WithEquation where
    open Rules S Ω T₀ L₀ R₀

    transport : ∀ {F d} →
      S ⊢ Δ ∶ F ∶ family (app p unit) →
      S ⊢ Δ ∶ d ∶ app F (app rebuilt unit) →
      D Δ d (app F b)
    transport dF dd = replaceD σ (stockMap h) refl refl refl (old dF) (old dd)

-- The original generic readout and seed do not coincide as raw terms.
different : app f unit ≡ R₀ → Empty
different ()

-- Context checks for the late input and a typed retraction. In the
-- special case z : Unit, contracting z to * is licensed in the old
-- calculus, independently of any equation about the opaque head.
private
  extend-ok : {Δ : Context V} {C : Tm V} →
              WellFormedContext S Δ → TypeFormation S Δ C →
              WellFormedContext S (extend-context Δ C)
  extend-ok d (type-formation n t) bound = type-formation n (weakening-typing t)
  extend-ok d t (free x) with d x
  ... | type-formation n e = type-formation n (weakening-typing e)

-- The decoder is independent of the pair assignment and the old seed.
module Retrieve {V : Set} (Δ : Context V) (p : Tm V) where
  contract : TypedSubstitution S (extend-context Δ unit-type) Δ (single unit)
  contract = typed-substitution images
    where
    images : (x : Lift V) → S ⊢ Δ ∶ single unit x
      ∶ substitute (single unit) (extend-context Δ unit-type x)
    images bound = type-unit
    images (free x) = transport-type (sym (instantiate-weaken (Δ x) unit)) (type-variable x)

  recover : ∀ {e} → S ⊢ extend-context Δ unit-type ∶ e ∶ weaken (app p unit) →
    S ⊢ Δ ∶ instantiate e unit ∶ app p unit
  recover d = transport-type (instantiate-weaken (app p unit) unit) (substitution-typing contract d)

module Receiver {V : Set} {Δ : Context V} {σ : W → Tm V}
                (h : TypedSubstitution S Ω Δ σ) (ok : WellFormedContext S Δ) where
  open At h

  formed : {C : Tm (Lift W)} → TypeFormation S Ports C →
    WellFormedContext S (Fresh.local-context C)
  formed (type-formation n d) = extend-ok ok (type-formation n (local d))

  late-ok : WellFormedContext S (extend-context Δ unit-type)
  late-ok = formed (type-formation 0 type-unit-type)

  open Retrieve Δ p

  -- Assuming the late packet exposes its typed contract right side,
  -- even this one open test suffices to retrieve the exact seed.
  exposed : S ⊢ extend-context Δ unit-type ∶ weaken b ∶ weaken (app p unit)
  exposed = weakening-typing seed

  retrieved : S ⊢ Δ ∶ instantiate (weaken b) unit ∶ app p unit
  retrieved = recover exposed

  exact : instantiate (weaken b) unit ≡ b
  exact = instantiate-weaken b unit
