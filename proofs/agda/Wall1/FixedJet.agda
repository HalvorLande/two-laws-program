{-# OPTIONS --safe --cubical --guardedness #-}

module Wall1.FixedJet where

-- Fixed-index test for the U8 transport obligation. Jet and LiftAt use
-- the fields of DiffJetRec and HorizontalLiftPkg, with jetData moved
-- OUT of the proposed answer and into the index of the question.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; isEquiv; idEquiv)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Unit.Base using (Unit; tt)

record Jet : Type₁ where
  field
    F : Type₀ → Type₀
    map : (A B : Type₀) → (A → B) → F A → F B
    η : (A : Type₀) → A → F A
    idempotent : (A : Type₀) → isEquiv (η (F A))
    bundle : Type₀ → Type₀
    bundleEq : (A : Type₀) → bundle A ≡ (Σ[ x ∈ A ] Σ[ y ∈ A ] (η A y ≡ η A x))
    project : (A : Type₀) → bundle A → A
    zeroJet : (A : Type₀) → A → bundle A
    retract : (A : Type₀) (x : A) → project A (zeroJet A x) ≡ x
    compat : (A : Type₀) → (Unit → A) → F A
    compatNat : (A : Type₀) (x : A) → compat A (λ _ → x) ≡ η A x
open Jet using (η)

record LiftAt (T : Jet) : Type₁ where
  field
    conn : (B : Type₀) (P : B → Type₀) (x y : B) → η T B x ≡ η T B y → P x ≃ P y
    connId : (B : Type₀) (P : B → Type₀) (x : B) → fst (conn B P x x refl) ≡ (λ v → v)
    hLift : (B : Type₀) (P : B → Type₀) (x y : B) → η T B x ≡ η T B y → P x → Σ B P
    hLiftProj : (B : Type₀) (P : B → Type₀) (x y : B) (α : η T B x ≡ η T B y)
                (v : P x) → fst (hLift B P x y α v) ≡ y
    holonomyLoop : (B : Type₀) (P : B → Type₀) (x : B) →
                   η T B x ≡ η T B x → η T B x ≡ η T B x → P x → P x
    holonomyRefl : (B : Type₀) (P : B → Type₀) (x : B) (v : P x) →
                   holonomyLoop B P x refl refl v ≡ v
open LiftAt

-- A necessary and sufficient condition for inhabitation, without changing
-- T or using a universe of predicates as a small test family.
record PathRetraction (T : Jet) : Type₁ where
  field
    back : (B : Type₀) (x y : B) → η T B x ≡ η T B y → x ≡ y
    back-refl : (B : Type₀) (x : B) → back B x x refl ≡ refl

  left-inverse : (B : Type₀) (x y : B) (p : x ≡ y) → back B x y (cong (η T B) p) ≡ p
  left-inverse B x y = J (λ z p → back B x z (cong (η T B) p) ≡ p) (back-refl B x)
open PathRetraction

recover : {T : Jet} → LiftAt T → PathRetraction T
back (recover L) B x y α = fst (conn L B (λ z → x ≡ z) x y α) refl
back-refl (recover L) B x i = connId L B (λ z → x ≡ z) x i refl

-- Only ordinary path induction and the identity equivalence are needed.
carry : {B : Type₀} (P : B → Type₀) {x y : B} → x ≡ y → P x ≃ P y
carry P {x} = J (λ z _ → P x ≃ P z) (idEquiv (P x))

build : {T : Jet} → PathRetraction T → LiftAt T
conn (build r) B P x y α = carry P (back r B x y α)
connId (build r) B P x =
  cong fst (cong (carry P) (back-refl r B x) ∙ JRefl (λ z _ → P x ≃ P z) (idEquiv (P x)))
hLift (build r) B P x y α v = y , fst (conn (build r) B P x y α) v
hLiftProj (build r) B P x y α v = refl
holonomyLoop (build r) B P x α β v =
  fst (conn (build r) B P x x β) (fst (conn (build r) B P x x α) v)
holonomyRefl (build r) B P x v i = connId (build r) B P x i (connId (build r) B P x i v)

-- Inhabitation pulls back along any unit-preserving comparison. In
-- particular a change of presentation with such maps both ways cannot
-- change inhabitation. Neither direction requires judgmental equalities.
pull : {T U : Jet} (f : (B : Type₀) → Jet.F T B → Jet.F U B) →
       ((B : Type₀) (x : B) → f B (η T B x) ≡ η U B x) →
       PathRetraction U → PathRetraction T
back (pull f h r) B x y α =
  back r B x y (transport (λ i → h B x i ≡ h B y i) (cong (f B) α))
back-refl (pull f h r) B x =
  cong (back r B x x) (fromPathP {A = λ i → h B x i ≡ h B x i} (λ _ → refl)) ∙ back-refl r B x

-- The concrete M9 implementation in the companion translator.
reader : Jet
reader = record
  { F = λ A → Unit → A
  ; map = λ _ _ f g u → f (g u)
  ; η = λ _ x _ → x
  ; idempotent = λ A → snd (isoToEquiv (iso (λ g _ → g) (λ h → h tt)
                                              (λ _ → refl) (λ _ → refl)))
  ; bundle = λ A → Σ[ x ∈ A ] Σ[ y ∈ A ] Path (Unit → A) (λ _ → y) (λ _ → x)
  ; bundleEq = λ _ → refl
  ; project = λ _ → fst
  ; zeroJet = λ _ x → x , x , refl
  ; retract = λ _ _ → refl
  ; compat = λ _ g → g
  ; compatNat = λ _ _ → refl
  }

evaluate : PathRetraction reader
back evaluate B x y α i = α i tt
back-refl evaluate B x = refl

reader-lift : LiftAt reader
reader-lift = build evaluate

-- A sufficient public interface even when the body is opaque.
from-evaluation : {T : Jet} (ev : (B : Type₀) → Jet.F T B → B) →
                  ((B : Type₀) (x : B) → ev B (η T B x) ≡ x) → LiftAt T
from-evaluation {T} ev β =
  build (pull {T} {reader} (λ B u _ → ev B u) (λ B x i _ → β B x i) evaluate)

-- The next two tests need only one family, with no flatness, functoriality
-- or descent assumption. The action on images of paths is forced by J.
record Action {B D : Type₀} (f : B → D) (P : B → Type₀) : Type₀ where
  field
    act : (x y : B) → f x ≡ f y → P x → P y
    at-id : (x : B) (v : P x) → act x x refl v ≡ v

  on-path : {x y : B} (p : x ≡ y) (v : P x) → act x y (cong f p) v ≡ subst P p v
  on-path {x} p v =
    J (λ y q → act x y (cong f q) v ≡ subst P q v)
      (at-id x v ∙ sym (substRefl {B = P} v)) p

  killed-loop : {x : B} (p : x ≡ x) → cong f p ≡ refl →
                (v : P x) → subst P p v ≡ v
  killed-loop {x} p h v =
    sym (on-path p v) ∙ cong (λ α → act x x α v) h ∙ at-id x v
open Action

restrict : {T : Jet} → LiftAt T → (B : Type₀) (P : B → Type₀) → Action (η T B) P
act (restrict L B P) x y α = fst (conn L B P x y α)
at-id (restrict L B P) x v i = connId L B P x i v

-- For the reader jet even the action on an arbitrary jet path is forced.
-- Unit's record eta makes (λ i _ → α i tt) definitionally equal to α.
reader-forced : {B : Type₀} {P : B → Type₀} (a : Action (η reader B) P)
                {x y : B} (α : η reader B x ≡ η reader B y) (v : P x) →
                act a x y α v ≡ subst P (back evaluate B x y α) v
reader-forced {B} a {x} {y} α = on-path a (back evaluate B x y α)

-- A second model of exactly the same abstract eleven fields.
collapse : Jet
collapse = record
  { F = λ _ → Unit
  ; map = λ _ _ _ _ → tt
  ; η = λ _ _ → tt
  ; idempotent = λ _ → snd (idEquiv Unit)
  ; bundle = λ A → Σ[ x ∈ A ] Σ[ y ∈ A ] (tt ≡ tt)
  ; bundleEq = λ _ → refl
  ; project = λ _ → fst
  ; zeroJet = λ _ x → x , x , refl
  ; retract = λ _ _ → refl
  ; compat = λ _ _ → tt
  ; compatNat = λ _ _ → refl
  }

-- A nontrivial univalent double cover, with the same base and family in
-- both tests. Univalence is used only to exhibit the twist.
open import Cubical.Foundations.Univalence using (ua; uaβ)
open import Cubical.Data.Bool.Base using (Bool; true; false; Bool→Type)
open import Cubical.Data.Bool.Properties using (notEquiv)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.HITs.S1.Base using (S¹; base; loop)

cover : S¹ → Type₀
cover base = Bool
cover (loop i) = ua notEquiv i

flips : subst cover loop true ≡ false
flips = uaβ notEquiv true

-- This aspect of holonomy follows for ANY normalized action on the cover.
forced-flip : {D : Type₀} {f : S¹ → D} (a : Action f cover) →
              act a base base (cong f loop) true ≡ false
forced-flip a = on-path a loop true ∙ flips

reader-holonomy : holonomyLoop reader-lift S¹ cover base (cong (η reader S¹) loop) refl true ≡ false
reader-holonomy =
  at-id a base (act a base base (cong (η reader S¹) loop) true) ∙ forced-flip a
  where a = restrict reader-lift S¹ cover

-- Control: the six fields alone do not link the named readout to conn.
-- Keep the very same connection and change only the last two fields.
constant-readout : LiftAt reader
constant-readout = record reader-lift
  { holonomyLoop = λ _ _ _ _ _ v → v
  ; holonomyRefl = λ _ _ _ _ → refl
  }

readout-ignores-loop :
  holonomyLoop constant-readout S¹ cover base (cong (η reader S¹) loop) refl true ≡ true
readout-ignores-loop = refl

connection-still-flips :
  fst (conn constant-readout S¹ cover base base (cong (η reader S¹) loop)) true ≡ false
connection-still-flips = forced-flip (restrict constant-readout S¹ cover)

no-collapsed-action : Action (η collapse S¹) cover → ⊥
no-collapsed-action a = subst Bool→Type (sym (killed-loop a loop refl true) ∙ flips) tt

no-uniform-lift : ((T : Jet) → LiftAt T) → ⊥
no-uniform-lift all = no-collapsed-action (restrict (all collapse) S¹ cover)

some-lift : Σ Jet LiftAt
some-lift = reader , reader-lift
