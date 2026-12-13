{-# OPTIONS --safe --without-K #-}

module RoutesClient where

-- The same one-head LambdaUnit signature and the SAME replacement
-- rule for every step. This is CompositionBridge's mixed calculus,
-- including import of previously converted evidence. No new equation
-- is installed for a composite. Pi and lambda are backend syntax here.
open import Agda.Builtin.Equality using (_≡_; refl)
open import CompositionBridge
open import CompositionClient using (family; here; module Example; module Reflexive)

open import LawV2.LambdaUnit.SubstitutionTypingV3 using (lift-context-renaming; weakening-context-renaming)

open Example using (S; W; Ω; T₀; L₀; R₀)
open Rules S Ω T₀ L₀ R₀

private
  variable V X : Set

w : Tm V → Tm V → Tm V
w p b = app (app (app (global 0) p) b) unit

inputs : Tm V → Tm V → W → Tm V
inputs p b bound = b
inputs p b (free bound) = p
inputs p b (free (free ()))

images : {Γ : Context V} {p b : Tm V} →
         D Γ p (family unit-type) → D Γ b (app p unit) → Map Ω Γ (inputs p b)
images dp db bound = db
images dp db (free bound) = dp
images dp db (free (free ()))

use : {Γ : Context V} {p b : Tm V} →
      D Γ p (family unit-type) → D Γ b (app p unit) → D Γ (w p b) (app p unit)
use dp db = reindex (images dp db) (old Example.left)

step : {Γ : Context V} {p b F d : Tm V} →
       D Γ p (family unit-type) → D Γ b (app p unit) →
       D Γ F (family (app p unit)) →
       D Γ d (app F (w p b)) → D Γ d (app F b)
step {p = p} {b} dp db = replaceD (inputs p b) (images dp db) refl refl refl

-- Γ = P, b : P(*), F : P(*) → U₀.  K is the constant motive at P(*).
-- The rule at K has literal ambient type K(*), which differs from
-- P(*) in this syntax. The conversions below are explicit.
open Example using (Γ; F; T; R)

P = weaken Example.P
K = lam unit-type (weaken T)
U = app K unit
b = R
a = w K b
start = w P a
middle = w P b

p-typed : D Γ P (family unit-type)
p-typed = varD (free (free bound))

b-typed : D Γ b T
b-typed = varD (free bound)

t-formed : D Γ T (sort 0)
t-formed = appD p-typed unitD

k-typed : D Γ K (family unit-type)
k-typed = lamD oneD (wkD t-formed)

u-formed : D Γ U (sort 0)
u-formed = appD k-typed unitD

b-at-U : D Γ b U
b-at-U = foldD oneD (wkD t-formed) unitD b-typed

a-at-U : D Γ a U
a-at-U = use k-typed b-at-U

a-typed : D Γ a T
a-typed = unfoldD oneD (wkD t-formed) unitD a-at-U

start-typed : D Γ start T
start-typed = use p-typed a-typed

middle-typed : D Γ middle T
middle-typed = use p-typed b-typed

f-typed : D Γ F (family T)
f-typed = varD bound

-- Specialize the inner rule to the predicates y ↦ F(y) and y ↦ F(w(P,y))
-- over K(*). We must type their bodies in the extended context.
Y = extend-context Γ U
y : Tm (Lift (Lift W))
y = here

y-typed : D Y y (weaken T)
y-typed = unfoldD oneD (wkD (wkD t-formed)) unitD (varD bound)

direct = app (weaken F) y
under = app (weaken F) (w (weaken P) y)

direct-formed : D Y direct (sort 0)
direct-formed = appD (wkD f-typed) y-typed

under-formed : D Y under (sort 0)
under-formed = appD (wkD f-typed) (use (wkD p-typed) y-typed)

-- Extend Γ once by arbitrary initial evidence. There is no independent
-- intermediate variable to stand in for the result of the first step.
Δ = extend-context Γ (app F start)
At : Tm (Lift W) → Tm (Lift (Lift W))
At t = weaken (app F t)

insert : {g : Tm (Lift (Lift W))} → D Y g (sort 0) →
         D (extend-context Δ (weaken U)) (rename (lift-map free) g) (sort 0)
insert = renameD (lift-map free)
  (lift-context-renaming free (weakening-context-renaming Γ (app F start)) U)

initial : D Δ here (At start)
initial = varD bound

outer-first : D Δ here (At a)
outer-first = step (wkD p-typed) (wkD a-typed) (wkD f-typed) initial

outer-end : D Δ here (At b)
outer-end = unfoldD (wkD u-formed) (insert direct-formed) (wkD b-at-U)
  (step (wkD k-typed) (wkD b-at-U) (wkD (lamD u-formed direct-formed))
    (foldD (wkD u-formed) (insert direct-formed) (wkD a-at-U) outer-first))

inner-first : D Δ here (At middle)
inner-first = unfoldD (wkD u-formed) (insert under-formed) (wkD b-at-U)
  (step (wkD k-typed) (wkD b-at-U) (wkD (lamD u-formed under-formed))
    (foldD (wkD u-formed) (insert under-formed) (wkD a-at-U) initial))

inner-end : D Δ here (At b)
inner-end = step (wkD p-typed) (wkD b-typed) (wkD f-typed) inner-first

-- The two derivations have exactly the same subject, target and context.
-- Their conversion histories need not be equal. Read the instances
-- converting the evidence (last first), ignoring type-family folds,
-- unfolds and derivations used only to establish well-typed parameters.
data Trace (V : Set) : Set where
  stop : Trace V
  via : Tm V → Tm V → Trace V → Trace V

read : {Γ : Context V} {t A : Tm V} → D Γ t A → Trace V
read (replaceD σ _ _ _ _ _ d) = via (σ (free bound)) (σ bound) (read d)
read (foldD _ _ _ d) = read d
read (unfoldD _ _ _ d) = read d
read _ = stop

outer-log : read outer-end ≡
            via (weaken K) (weaken b) (via (weaken P) (weaken a) stop)
outer-log = refl

inner-log : read inner-end ≡
            via (weaken P) (weaken b) (via (weaken K) (weaken b) stop)
inner-log = refl

different : read outer-end ≡ read inner-end → Empty
different ()

distinct-derivations : outer-end ≡ inner-end → Empty
distinct-derivations e = different (inspect e)
  where
  inspect : {d f : D Δ here (At b)} → d ≡ f → read d ≡ read f
  inspect refl = refl

-- Literal LambdaUnit has no transport constructor.
stock-fails : S ⊢ Δ ∶ here ∶ At b → Empty
stock-fails ()

-- Both routes are also blocked in the mixed grammar with only
-- reflexive replacement, even allowing both type-family conversions.
module ReflexiveOnly where
  module Rfl = Rules S Ω T₀ L₀ L₀
  module Test = Reflexive S Ω T₀ L₀
  impossible : Rfl.D Δ here (At b) → Empty
  impossible d with Test.id-requires-coincidence {x = bound} {L = start} {R = b}
      (Rfl.lamD (Rfl.appD (Rfl.varD bound) start-ok) d)
    where
    -- In a literal LambdaUnit typing a is first at K(*), hence the
    -- two small-family conversions are still needed to type start.
    p : Rfl.D Γ P (family unit-type)
    p = Rfl.varD (free (free bound))
    t : Rfl.D Γ T (sort 0)
    t = Rfl.appD p Rfl.unitD
    ak : Rfl.D Γ a U
    ak = Rfl.appD (Rfl.appD
      (Rfl.appD (Rfl.globalD {n = 0} refl Example.declaration-forms)
        (Rfl.lamD Rfl.oneD (Rfl.wkD t)))
      (Rfl.foldD Rfl.oneD (Rfl.wkD t) Rfl.unitD (Rfl.varD (free bound)))) Rfl.unitD
    start-ok : Rfl.D Γ start T
    start-ok = Rfl.appD (Rfl.appD
      (Rfl.appD (Rfl.globalD {n = 0} refl Example.declaration-forms) p)
      (Rfl.unfoldD Rfl.oneD (Rfl.wkD t) Rfl.unitD ak)) Rfl.unitD
  ... | ()

-- A downstream client may depend on the transported argument in
-- its result type. Supply either derivation of the same evidence.
module Client {t A : Tm (Lift (Lift (Lift W)))}
              (client : D (extend-context Δ (At b)) t A) where
  after-outer after-inner : D Δ (instantiate t here) (instantiate A here)
  after-outer = cut client outer-end
  after-inner = cut client inner-end

open import LawV2.LambdaUnit.SubstitutionReduction using (beta-contractum-naturality; public-delta-naturality)

module Along {V : Set} {Θ : Context V} {σ : Lift (Lift W) → Tm V}
             (h : Map Δ Θ σ) where
  outer inner : D Θ (σ bound) (substitute σ (At b))
  outer = reindex h outer-end
  inner = reindex h inner-end

  module Apply {t A : Tm (Lift (Lift (Lift W)))}
             (client : D (extend-context Δ (At b)) t A) where
    -- First reindex, then supply the operand using either proof.
    application : D Θ (σ bound) (substitute σ (At b)) →
      D Θ (substitute σ (instantiate t here)) (substitute σ (instantiate A here))
    application d = cast (sym (beta-contractum-naturality σ t here))
      (sym (beta-contractum-naturality σ A here)) (cut (reindex (liftD h (At b)) client) d)

    -- Both orders of specialization agree on subject and result type.
    outer-now inner-now outer-later inner-later :
      D Θ (substitute σ (instantiate t here)) (substitute σ (instantiate A here))
    outer-now = application outer
    inner-now = application inner
    outer-later = reindex h (Client.after-outer client)
    inner-later = reindex h (Client.after-inner client)

-- Reindexing preserves these logs with precisely one qualification.
-- The replacement for the original evidence variable can have its own
-- conversion history. Both routes use that same initial history.
private
  read-cast : {Γ : Context V} {s t A B : Tm V} →
              (e : s ≡ t) (p : A ≡ B) (d : D Γ s A) →
              read (cast e p d) ≡ read d
  read-cast refl refl d = refl

  record-at : {Γ : Context X} {Θ : Context V} {σ : X → Tm V}
              {t A : Tm X} → Map Γ Θ σ → D Γ t A → Trace V
  record-at h (varD x) = read (h x)
  record-at {σ = σ} h (replaceD ρ _ _ _ _ _ d) =
    via (substitute σ (ρ (free bound))) (substitute σ (ρ bound)) (record-at h d)
  record-at h (foldD _ _ _ d) = record-at h d
  record-at h (unfoldD _ _ _ d) = record-at h d
  record-at _ _ = stop

  records : {Γ : Context X} {Θ : Context V} {σ : X → Tm V} {t A : Tm X}
            (h : Map Γ Θ σ) (d : D Γ t A) →
            read (reindex h d) ≡ record-at h d
  records h (sortD _) = refl
  records h unitD = refl
  records h oneD = refl
  records h (varD _) = refl
  records {Θ = Θ} {σ = σ} h (globalD {e = e} ok ty) = read-cast refl
    (sym (public-delta-naturality σ (declared-type e))) (globalD {Γ = Θ} ok ty)
  records h (piD _ _) = refl
  records h (lamD _ _) = refl
  records {σ = σ} h (appD {B = B} {a = a} g u) = read-cast refl
    (sym (beta-contractum-naturality σ B a)) (appD (reindex h g) (reindex h u))
  records {σ = σ} h (foldD {B = B} {a = a} _ _ _ d) =
    trans (read-cast refl (beta-contractum-naturality σ B a) (reindex h d)) (records h d)
  records {σ = σ} h (unfoldD {B = B} {a = x} a c u d) = trans
    (read-cast refl (sym (beta-contractum-naturality σ B x))
      (unfoldD (reindex h a) (reindex (liftD h _) c) (reindex h u) (reindex h d)))
    (records h d)
  records h (replaceD _ _ _ _ _ _ d) = cong (via _ _) (records h d)

open import Agda.Builtin.Nat using (Nat; zero; suc)

private
  -- Raw instance records remember the seed, even when the two
  -- specialized motives become indistinguishable to a consumer.
  height : Tm V → Nat
  height (app (app _ y) _) = suc (height y)
  height _ = zero

  longer : ∀ n → suc n ≡ n → Empty
  longer zero ()
  longer (suc n) eq = longer n (inject eq)
    where
    inject : ∀ {m n} → suc m ≡ suc n → m ≡ n
    inject refl = refl

  second : {r s t u p q x y : Tm V} {i j : Trace V} →
           via r s (via t u i) ≡ via p q (via x y j) → u ≡ y
  second refl = refl

module History {V : Set} {Θ : Context V} {σ : Lift (Lift W) → Tm V}
               (h : Map Δ Θ σ) where
  open Along h
  at : Tm (Lift W) → Tm V
  at x = substitute σ (weaken x)

  log₁ : read outer ≡ via (at K) (at b) (via (at P) (at a) (read (h bound)))
  log₁ = records h outer-end

  log₂ : read inner ≡ via (at P) (at b) (via (at K) (at b) (read (h bound)))
  log₂ = records h inner-end

  separate : read outer ≡ read inner → Empty
  separate e = longer (height (at b))
    (cong height (second (trans (sym log₁) (trans e log₂))))
