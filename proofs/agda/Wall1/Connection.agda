{-# OPTIONS --safe --cubical --guardedness #-}

module Wall1.Connection where

open import Cubical.Foundations.Prelude hiding (lift)
open import Cubical.Foundations.Equiv using (_≃_; compEquiv; invEquiv; invEq; secEq; retEq)
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Foundations.Transport using (substComposite)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Data.Bool.Base using (Bool; true; false)
open import Cubical.Data.Bool.Properties using (false≢true)
open import Cubical.HITs.S1.Base using (S¹; base; loop)
import Wall1.FixedJet as Old
open Old using (Jet; cover)
open Jet using (η)

-- Local to one family. There is no independent lift or holonomy field.
-- Composition on all infinitesimal triangles is deliberately not assumed.
record Connection {B D : Type₀} (f : B → D) (P : B → Type₀) : Type₀ where
  field
    move : (x y : B) → f x ≡ f y → P x ≃ P y
    unit : (x : B) (v : P x) → fst (move x x refl) v ≡ v

  lift : (x y : B) → f x ≡ f y → P x → Σ B P
  lift x y α v = y , fst (move x y α) v

  endpoint : (x y : B) (α : f x ≡ f y) (v : P x) → fst (lift x y α v) ≡ y
  endpoint _ _ _ _ = refl

  hol : (x : B) → f x ≡ f x → P x → P x
  hol x α = fst (move x x α)

  action : Old.Action f P
  action = record { act = λ x y α → fst (move x y α) ; at-id = unit }

  on-base : {x : B} (p : x ≡ x) (v : P x) →
            hol x (cong f p) v ≡ subst P p v
  on-base p v = Old.Action.on-path action p v

  -- The two-loop observable of the old interface is now computed.
  twice : (x : B) → f x ≡ f x → f x ≡ f x → P x → P x
  twice x α β v = hol x β (hol x α v)

  twice-unit : (x : B) (v : P x) → twice x refl refl v ≡ v
  twice-unit x v = unit x (hol x refl v) ∙ unit x v

  Composes : Type₀
  Composes = (x y z : B) (α : f x ≡ f y) (β : f y ≡ f z) (v : P x) →
    fst (move x z (α ∙ β)) v ≡ fst (move y z β) (fst (move x y α) v)

open Connection using (move; unit; hol; on-base)

-- A descended family is a positive control, already solvable from the
-- descent data. Composition is proved here, not silently imposed above.
descend : {B D : Type₀} (f : B → D) (Q : D → Type₀) → Connection f (λ x → Q (f x))
move (descend f Q) x y α = pathToEquiv (cong Q α)
unit (descend f Q) x v = transportRefl v

descend-composes : {B D : Type₀} (f : B → D) (Q : D → Type₀) →
                   Connection.Composes (descend f Q)
descend-composes f Q x y z α β v = substComposite Q α β v

-- The connection transforms by conjugation under arbitrary fiberwise
-- changes of coordinates. The transported input has the transported output.
module Relabel {B D : Type₀} {f : B → D} {P Q : B → Type₀}
               (e : (x : B) → P x ≃ Q x) (k : Connection f P) where
  renamed : Connection f Q
  move renamed x y α = compEquiv (invEquiv (e x)) (compEquiv (move k x y α) (e y))
  unit renamed x w = cong (fst (e x)) (unit k x (invEq (e x) w)) ∙ secEq (e x) w

  square : (x y : B) (α : f x ≡ f y) (v : P x) →
           fst (move renamed x y α) (fst (e x) v) ≡ fst (e y) (fst (move k x y α) v)
  square x y α v = cong (λ u → fst (e y) (fst (move k x y α) u)) (retEq (e x) v)

  moved : (x : B) (α : f x ≡ f x) (v : P x) → (hol k x α v ≡ v → ⊥) →
          hol renamed x α (fst (e x) v) ≡ fst (e x) v → ⊥
  moved x α v ne eq = ne (sym (retEq (e x) (hol k x α v)) ∙
    cong (invEq (e x)) (sym (square x x α v) ∙ eq) ∙ retEq (e x) v)

-- Retain the original all-families quantifier for comparison. Only the
-- connection fields of an old package survive migration.
Global : Jet → Type₁
Global T = (B : Type₀) (P : B → Type₀) → Connection (η T B) P

restrict : {T : Jet} → Old.LiftAt T → Global T
move (restrict w B P) = Old.LiftAt.conn w B P
unit (restrict w B P) x v i = Old.LiftAt.connId w B P x i v

expand : {T : Jet} → Global T → Old.LiftAt T
Old.LiftAt.conn (expand g) B P = move (g B P)
Old.LiftAt.connId (expand g) B P x i v = unit (g B P) x v i
Old.LiftAt.hLift (expand g) B P = Connection.lift (g B P)
Old.LiftAt.hLiftProj (expand g) B P = Connection.endpoint (g B P)
Old.LiftAt.holonomyLoop (expand g) B P = Connection.twice (g B P)
Old.LiftAt.holonomyRefl (expand g) B P = Connection.twice-unit (g B P)

global-needs-retraction : {T : Jet} → Global T → Old.PathRetraction T
global-needs-retraction {T} g = Old.recover (expand {T} g)

retraction-suffices : {T : Jet} → Old.PathRetraction T → Global T
retraction-suffices r = restrict (Old.build r)

-- The client fixes the jet, family, loop and test input BEFORE any
-- candidate is tried. Local payment does not imply a Global operation.
record Problem : Type₁ where
  constructor request
  field
    T : Jet
    B : Type₀
    P : B → Type₀
    x : B
    ℓ : x ≡ x
    v : P x

  Motion : Type₀
  Motion = subst P ℓ v ≡ v → ⊥

  Ext : Type₀
  Ext = Connection (η T B) P

  record Payment : Type₀ where
    constructor pay
    field
      connection : Ext
      nontrivial : hol connection x (cong (η T B) ℓ) v ≡ v → ⊥

    observed : Motion
    observed fixed = nontrivial (on-base connection ℓ v ∙ fixed)

  complete : Motion → Ext → Payment
  complete m k = pay k (λ eq → m (sym (on-base k ℓ v) ∙ eq))

  obstructed : (cong (η T B) ℓ ≡ refl) → Payment → ⊥
  obstructed h w = Payment.nontrivial w (cong (λ p → hol k x p v) h ∙ unit k x v)
    where k = Payment.connection w

-- A single fixed question throughout the ledger. Public justification
-- is separate from semantic inhabitance. Origin, before and after must
-- be supplied by the host verifier for the indexed question.
module Ledger (q : Problem) (Origin : Type₀)
              (Before After : Problem.Payment q → Type₀) where
  open Problem q

  record Debt : Type₀ where
    field
      use : Origin
      underivable : (Σ Payment Before) → ⊥

  record Discharge : Type₀ where
    field
      debt : Debt
      filler : Payment
      replay : After filler

  already-paid : (w : Payment) → Before w → Debt → ⊥
  already-paid w d live = Debt.underivable live (w , d)

  infeasible : (Payment → ⊥) → Discharge → ⊥
  infeasible refute d = refute (Discharge.filler d)

  no-descent : ((w : Payment) → After w → Before w) → Discharge → ⊥
  no-descent rollback d = already-paid _ (rollback _ (Discharge.replay d)) (Discharge.debt d)

-- Regression tests with exactly the same twisted family and observation.
twist : Jet → Problem
twist T = request T S¹ cover base loop true

swap-motion : (T : Jet) → Problem.Motion (twist T)
swap-motion T e = false≢true (sym Old.flips ∙ e)

reader-paid : Problem.Payment (twist Old.reader)
reader-paid = Problem.complete (twist Old.reader) (swap-motion Old.reader)
              (restrict Old.reader-lift S¹ cover)

collapsed-impossible : Problem.Payment (twist Old.collapse) → ⊥
collapsed-impossible = Problem.obstructed (twist Old.collapse) refl

-- The old identity readout cannot agree with the normalized one.
bad-readout-rejected :
  Old.LiftAt.holonomyLoop Old.constant-readout S¹ cover base
    (cong (η Old.reader S¹) loop) refl true ≡
  Connection.twice (restrict Old.constant-readout S¹ cover) base
    (cong (η Old.reader S¹) loop) refl true → ⊥
bad-readout-rejected e = false≢true (sym Old.reader-holonomy ∙ sym e)
