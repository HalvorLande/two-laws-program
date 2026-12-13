{-# OPTIONS --safe --cubical --guardedness #-}

module Wall1.ActionWitness where

-- External model of an explicitly proof-relevant computation port at
-- one constant motive. The admitted kernel need not expose that port,
-- nor contain this carrier, the cover, or elimination of paths.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv using (_≃_; invEq)
open import Cubical.Foundations.Equiv.Properties using (congEquiv)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Data.Bool using (Bool; true; false; false≢true; not; not≢const)
open import Cubical.Data.Empty using (⊥; rec; isProp⊥)
open import Cubical.Data.Sigma using (Σ≡Prop)
open import Cubical.HITs.Delooping.Two.Base using (Bℤ₂; base; loop; loop²; trunc; module Elim)
open import Cubical.HITs.Delooping.Two.Properties using (module Embed)
open Embed using (El)
import Wall1.Involution as I2
module C = I2.Coherent

-- Same response at EVERY seed. The only variable is its computation
-- proof. The carrier is already a groupoid with a two-element loop
-- space. The argument does not generate such a carrier from Unit.
reply : Bℤ₂ → Unit → Bℤ₂
reply x _ = x

Beta : Type₀
Beta = (x : Bℤ₂) → reply x tt ≡ x

idle : Beta
idle _ = refl

private
  -- Every proposition over the connected carrier follows from its
  -- instance at the base. No chosen route to each point is needed.
  spread : (P : Bℤ₂ → Type₀) → ((x : Bℤ₂) → isProp (P x)) →
           P base → (x : Bℤ₂) → P x
  spread P prop at-base = Elim.elim P at-base along
    (isSet→SquareP (λ i j → isProp→isSet (prop (loop² i j))) along refl refl along)
    (isOfHLevel→isOfHLevelDep 3 (λ x → isSet→isGroupoid (isProp→isSet (prop x))))
    where
    along : PathP (λ i → P (loop i)) at-base at-base
    along = isProp→PathP (λ i → prop (loop i)) at-base at-base

  Other : Bℤ₂ → Type₀
  Other x = Σ[ p ∈ (x ≡ x) ] (p ≡ refl → ⊥)

  moves : loop ≡ refl → ⊥
  moves eq = false≢true (sym (C.compute false) ∙
    cong (C.read base) (sym eq) ∙ C.compute true)

  only : (p : base ≡ base) → (p ≡ refl → ⊥) → loop ≡ p
  only p apart = cases (C.read base p) (C.recover base p)
    where
    cases : (b : Bool) → C.name b ≡ p → loop ≡ p
    cases false eq = rec (apart (sym eq))
    cases true eq = eq

  unique : (x : Bℤ₂) → isContr (Other x)
  unique = spread (λ x → isContr (Other x)) (λ _ → isPropIsContr)
    ((loop , moves) , λ where
      (p , apart) → Σ≡Prop (λ _ → isPropΠ (λ _ → isProp⊥)) (only p apart))

turn : Beta
turn x = fst (fst (unique x))

nontrivial : (x : Bℤ₂) → turn x ≡ refl → ⊥
nontrivial x = snd (fst (unique x))

-- Only the action of transport on one fixed test is returned, with
-- no access to a name, syntax, digest, inverse, or history of the proof.
run : Beta → (x : Bℤ₂) (P : Bℤ₂ → Type₀) → P x → P x
run β x P d = subst P (β x) d

observe : Beta → Bool
observe β = run β base El false

choose : Bool → Beta
choose false = idle
choose true = turn

action : (b : Bool) → observe (choose b) ≡ b
action false = C.compute false
action true = C.compute true

-- Equality at the base determines the whole family of proofs, since
-- equality between paths in this groupoid is a proposition.
at-base : (β γ : Beta) → β base ≡ γ base → β ≡ γ
at-base β γ p = funExt (spread (λ x → β x ≡ γ x)
  (λ x → trunc x x (β x) (γ x)) p)

restore : (β : Beta) → choose (observe β) ≡ β
restore β = at-base _ β (named (observe β) ∙ C.recover base (β base))
  where
  named : (b : Bool) → choose b base ≡ C.name b
  named false = refl
  named true = refl

complete : Beta ≃ Bool
complete = isoToEquiv (iso observe choose action restore)

-- Commutation with every invertible recoding of the seed type leaves
-- both choices available. An equivalence preserves nontriviality of
-- paths. At each point there is just one such loop.
private
  preserves : (e : Bℤ₂ ≃ Bℤ₂) (x : Bℤ₂) →
              cong (fst e) (turn x) ≡ refl → ⊥
  preserves e x p = nontrivial x (invEq (congEquiv
    {x = turn x} {y = refl} (congEquiv {x = x} {y = x} e)) p)

  turn-natural : (e : Bℤ₂ ≃ Bℤ₂) (x : Bℤ₂) →
                 cong (fst e) (turn x) ≡ turn (fst e x)
  turn-natural e x = sym (cong fst (snd (unique (fst e x))
    (cong (fst e) (turn x) , preserves e x)))

equivariant : (β : Beta) (e : Bℤ₂ ≃ Bℤ₂) (x : Bℤ₂) →
              cong (fst e) (β x) ≡ β (fst e x)
equivariant β e x = cong (λ γ → cong (fst e) (γ x)) (sym (restore β))
                  ∙ compare (observe β) ∙ cong (λ γ → γ (fst e x)) (restore β)
  where
  compare : (b : Bool) → cong (fst e) (choose b x) ≡ choose b (fst e x)
  compare false = refl
  compare true = turn-natural e x

-- One extra naturality square, even at just one point, destroys the
-- distinction. Constancy of the map makes its action reflexive.
collapse : (β : Beta) →
           cong (λ (_ : Bℤ₂) → base) (β base) ≡ β base → β ≡ idle
collapse β square = at-base β idle (sym square)

-- At fixed P and d an independent reader can have access to all
-- shared endpoint information. Its answer still has to be one value.
-- Conversely the single transmitted observation recovers every test.
separates : observe idle ≡ observe turn → ⊥
separates p = false≢true (sym (action false) ∙ p ∙ action true)

module Store {T : Type₀} (visible : Beta → T) where
  isolated : (visible idle ≡ visible turn) → (d : T → Bool) →
             ((β : Beta) → d (visible β) ≡ observe β) → ⊥
  isolated same d ok = separates (sym (ok idle) ∙ cong d same ∙ ok turn)

  module Preserved (d : T → Bool) (ok : (β : Beta) → d (visible β) ≡ observe β) where
    replay : (β : Beta) → choose (d (visible β)) ≡ β
    replay β = cong choose (ok β) ∙ restore β

    all-actions : (β : Beta) (x : Bℤ₂) (P : Bℤ₂ → Type₀) (v : P x) →
                  run (choose (d (visible β))) x P v ≡ run β x P v
    all-actions β x P v = cong (λ γ → run γ x P v) (replay β)

-- The body, its application and every old operation on the body stay
-- fixed. No restriction on how much visible information is retained.
body : Beta → Bℤ₂ → Unit → Bℤ₂
body β = reply

module OnSection = Store body
no-body-reader : (d : (Bℤ₂ → Unit → Bℤ₂) → Bool) →
                 ((β : Beta) → d (body β) ≡ observe β) → ⊥
no-body-reader = OnSection.isolated refl

-- A test is bound to agree for both proofs if its supplied input
-- already varies coherently over the seeds. This direction applies
-- to every family. For set fibers the converse also holds here.
module Client (P : Bℤ₂ → Type₀) (d : P base) where
  Extends = Σ[ s ∈ ((x : Bℤ₂) → P x) ] (s base ≡ d)
  Blind = (β γ : Beta) → run β base P d ≡ run γ base P d

  fixed : Extends → (β : Beta) → run β base P d ≡ d
  fixed (s , at-d) β = cong (subst P (β base)) (sym at-d)
                     ∙ fromPathP (λ i → s (β base i)) ∙ at-d

  blind : Extends → Blind
  blind ext β γ = fixed ext β ∙ sym (fixed ext γ)

  -- Extending d needs an agreement on the generator. The relation
  -- and the remaining coherences follow from the set hypothesis.
  extend-value : ((x : Bℤ₂) → isSet (P x)) → Blind → Extends
  extend-value sets same = Elim.elim P d along
    (isSet→SquareP (λ i j → sets (loop² i j)) along refl refl along)
    (isOfHLevel→isOfHLevelDep 3 (λ x → isSet→isGroupoid (sets x))) , refl
    where
    along : PathP (λ i → P (loop i)) d d
    along = toPathP (same turn idle ∙ substRefl {B = P} d)

  -- For any already fixed section, discarding the comparison leaves
  -- the old value itself as a correct implementation of this test.
  section : (s : (x : Bℤ₂) → P x) (eq : s base ≡ d) →
            (β : Beta) → d ≡ run β base P d
  section s eq β = sym (fixed (s , eq) β)

constant : (A : Type₀) (d : A) (β : Beta) → run β base (λ _ → A) d ≡ d
constant A d = Client.fixed (λ _ → A) d ((λ _ → d) , refl)

module Flag = Client El false

local-only : Flag.Extends → ⊥
local-only ext = separates (Flag.blind ext idle turn)

-- A public operation requiring no chosen flag, globally or locally.
-- Freeze the domain at the old seed x and let the codomain vary with
-- the target z. The input identity exists uniformly on the diagonal.
-- Extending it in z while x is held fixed would be stronger.
Arrow : Bℤ₂ → Bℤ₂ → Type₀
Arrow x z = El x → El z

apply : Beta → (x : Bℤ₂) → El x → El x
apply β x = run β x (Arrow x) (λ v → v)

evaluation : (β : Beta) (x : Bℤ₂) (v : El x) → run β x El v ≡ apply β x v
evaluation β x v = fromPathP {A = λ i → El (β x i)}
  (λ i → subst-filler (Arrow x) (β x) (λ d → d) i v)

-- The action on the identity function moves every argument at every
-- point, while the comparison of the very same endpoints by reflexivity
-- fixes every argument.
moves-every : (x : Bℤ₂) (v : El x) → apply turn x v ≡ v → ⊥
moves-every = spread (λ x → (v : El x) → apply turn x v ≡ v → ⊥)
  (λ _ → isPropΠ2 (λ _ _ → isProp⊥))
  (λ v eq → not≢const v (sym (C.execute v) ∙ evaluation turn base v ∙ eq))

idle-fixed : (x : Bℤ₂) (v : El x) → apply idle x v ≡ v
idle-fixed x v = sym (evaluation idle x v) ∙ substRefl {B = El} {x = x} v

different : (x : Bℤ₂) → apply idle x ≡ apply turn x → ⊥
different = spread (λ x → apply idle x ≡ apply turn x → ⊥)
  (λ _ → isPropΠ (λ _ → isProp⊥)) (λ eq → moves-every base false
    (sym (funExt⁻ eq false) ∙ idle-fixed base false))

-- The observer need not be given the reference seed. Agreement at
-- any seed forces agreement of all possible actions at all seeds.
identifies : (β γ : Beta) (x : Bℤ₂) → apply β x ≡ apply γ x → β ≡ γ
identifies β γ = spread (λ x → apply β x ≡ apply γ x → β ≡ γ)
  (λ _ → isPropΠ (λ _ → isSetΠ (λ x → trunc x x) β γ))
  (λ eq → sym (restore β) ∙ cong choose (evaluation β base false
    ∙ funExt⁻ eq false ∙ sym (evaluation γ base false)) ∙ restore γ)

no-global-flag : ((x : Bℤ₂) → El x) → ⊥
no-global-flag s = moves-every base (s base) (sym (evaluation turn base (s base))
  ∙ Client.fixed El (s base) (s , refl) turn)

no-frozen-section : (x : Bℤ₂) →
  ((f : (z : Bℤ₂) → Arrow x z) → ⊥)
no-frozen-section = spread (λ x → ((z : Bℤ₂) → Arrow x z) → ⊥)
  (λ _ → isPropΠ (λ _ → isProp⊥))
  (λ f → no-global-flag (λ z → f z false))

-- If the domain is allowed to move as well, the SAME pointwise
-- input extends globally. This client cannot see either choice.
diagonal : (β : Beta) (x : Bℤ₂) →
  run β x (λ z → El z → El z) (λ v → v) ≡ (λ v → v)
diagonal β x = fromPathP {A = λ i → El (β x i) → El (β x i)} (λ i v → v)

-- A fixed contract can have an independent implementation. Each
-- fiber is binary. Finding the unique different element needs no
-- comparison proof as an input. This is an external construction,
-- not evidence for a primitive operation at the founding boundary.
private
  Spare : (x : Bℤ₂) → El x → Type₀
  Spare x v = Σ[ w ∈ El x ] (w ≡ v → ⊥)

  opposite : (v w : Bool) → (w ≡ v → ⊥) → not v ≡ w
  opposite false false apart = rec (apart refl)
  opposite false true _ = refl
  opposite true false _ = refl
  opposite true true apart = rec (apart refl)

  binary : (x : Bℤ₂) (v : El x) → isContr (Spare x v)
  binary = spread (λ x → (v : El x) → isContr (Spare x v))
    (λ _ → isPropΠ (λ _ → isPropIsContr))
    (λ v → (not v , not≢const v) , λ where
      (w , apart) → Σ≡Prop (λ _ → isPropΠ (λ _ → isProp⊥)) (opposite v w apart))

complement : (x : Bℤ₂) → El x → El x
complement x v = fst (fst (binary x v))

implements-turn : (x : Bℤ₂) → complement x ≡ apply turn x
implements-turn x = funExt λ v → cong fst (snd (binary x v)
  (apply turn x v , moves-every x v))
