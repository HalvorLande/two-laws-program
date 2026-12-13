{-# OPTIONS --safe --cubical --guardedness #-}

module Wall1.CovariantProps where

open import Cubical.Foundations.Prelude hiding (empty)
open import Cubical.Foundations.Equiv using (_≃_; idEquiv; invEq; secEq; invEquiv; compEquiv)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Foundations.Univalence using (ua)
open import Cubical.Foundations.HLevels using (isPropΣ; isPropΠ; hProp; isSetHProp)
open import Cubical.Data.Unit using (Unit; tt; isPropUnit)
open import Cubical.Data.Empty using (⊥; isProp⊥; rec)
open import Cubical.Data.Bool using (Bool; false; true; false≢true; not; notnot)
open import Cubical.Relation.Nullary.Base using (Dec; yes; no)
open import Wall1.SubstitutionObjects using (module Public; Over)

Four : Type₀
Four = Σ Bool (λ _ → Bool)

-- Different codes at the universe level need not give distinct
-- terms of any one public type. Codes have no assumed small code.
module Thin (Code : Type₁) (El : Code → Type₀) (thin : ∀ c → isProp (El c)) where
  open Public Code El
  small : ∀ {X} → Rep X → isProp X
  small (c , e) = subst isProp (ua e) (thin c)

  separate : ∀ {e u} → (El e → ⊥) → El u → e ≡ u → ⊥
  separate impossible x p = impossible (subst El (sym p) x)

  -- Recording a distinction of codes in an existing small object
  -- would have to reflect that distinction on two elements.
  no-reflection : {X : Type₀} → Rep X → (encode : Code → X) →
                  {e u : Code} → (e ≡ u → ⊥) →
                  (encode e ≡ encode u → e ≡ u) → ⊥
  no-reflection r encode apart reflect = apart (reflect (small r _ _))

  no-two : Rep Bool → ⊥
  no-two b = false≢true (small b false true)

  no-four : Rep Four → ⊥
  no-four d = false≢true (cong snd (small d (true , false) (true , true)))

  fixed : ∀ {X} → Rep X → (f : X → X) (x : X) → f x ≡ x
  fixed r f x = small r (f x) x

  -- Applies at every represented fiber, even over a non-set base.
  no-motion : {ℓ : Level} {B : Type ℓ} (D : B → Type₀) {b : B} →
              Rep (D b) → (p : b ≡ b) (x : D b) → subst D p x ≡ x
  no-motion D r p = fixed r (subst D p)

-- Open range of codes. Neither decidability nor a cap on the number
-- of admitted propositions is used to establish substitution closure.
module Props where
  Code = hProp ℓ-zero
  El : Code → Type₀
  El = fst
  open Public Code El
  open Thin Code El snd public

  empty unit : Code
  empty = ⊥ , isProp⊥
  unit = Unit , isPropUnit
  distinct : empty ≡ unit → ⊥
  distinct = separate {empty} {unit} (λ x → x) tt

  set-codes : isSet Code
  set-codes = isSetHProp

  represent : ∀ {X} → isProp X → Rep X
  represent p = (_ , p) , idEquiv _

  both : Both
  Both.total both a P p = represent (isPropΣ (small a) (λ x → small (p x)))
  Both.sections both a P p = represent (isPropΠ (λ x → small (p x)))

  closed : Closure
  closed = assemble both

-- A sharper finite control with exactly the empty and unit codes.
module TwoCodes where
  data Code : Type₁ where empty unit : Code

  El : Code → Type₀
  El empty = ⊥
  El unit = Unit

  thin : ∀ c → isProp (El c)
  thin empty = isProp⊥
  thin unit = isPropUnit

  open Public Code El
  open Thin Code El thin public

  distinct : empty ≡ unit → ⊥
  distinct = separate {empty} {unit} (λ x → x) tt

  decide : ∀ {X} → Rep X → Dec X
  decide (empty , e) = no (invEq e)
  decide (unit , e) = yes (fst e tt)

  represent : ∀ {X} → isProp X → Dec X → Rep X
  represent p (yes x) = unit , isoToEquiv (iso (λ _ → x) (λ _ → tt) (p x) (λ _ → refl))
  represent p (no n) = empty , isoToEquiv (iso rec n (λ x → rec (n x)) (λ ()))

  total? : {X : Type₀} → Rep X → (P : X → Type₀) →
           (∀ x → Rep (P x)) → Dec (Σ X P)
  total? a P p with decide a
  ... | no n = no (λ t → n (fst t))
  ... | yes x with decide (p x)
  ...   | yes v = yes (x , v)
  ...   | no n = no (λ t → n (subst P (small a (fst t) x) (snd t)))

  sections? : {X : Type₀} → Rep X → (P : X → Type₀) →
              (∀ x → Rep (P x)) → Dec ((x : X) → P x)
  sections? a P p with decide a
  ... | no n = yes (λ x → rec (n x))
  ... | yes x with decide (p x)
  ...   | yes v = yes (λ y → subst P (small a x y) v)
  ...   | no n = no (λ f → n (f x))

  both : Both
  Both.total both a P p =
    represent (isPropΣ (small a) (λ x → small (p x))) (total? a P p)
  Both.sections both a P p =
    represent (isPropΠ (λ x → small (p x))) (sections? a P p)

  closed : Closure
  closed = assemble both

-- Positive control. Just the root substitution question on a constant
-- Bool display, or total-space formation there, represents Four.
module Supply (Code : Type₁) (El : Code → Type₀) where
  open Public Code El
  module Pair = At Bool (λ _ → Bool)
  root : Rep (Over (λ (_ : Unit) → tt) (λ _ → Four)) → Rep Four
  root = repackage Pair.point

  four : Rep Bool → Both → Rep Four
  four two b = Both.total b two (λ _ → Bool) (λ _ → two)

  from-closure : Rep Bool → Rep Unit → Closure → Rep Four
  from-closure two one close = four two (derive one close)

-- An external symmetry of the resulting model. Public command
-- admission is a further premise, even for a represented carrier.
turn : Four → Four
turn (v , h) = v , not h

twice : ∀ x → turn (turn x) ≡ x
twice (v , h) = cong (v ,_) (notnot h)

exchange : Four ≃ Four
exchange = isoToEquiv (iso turn turn twice twice)

preserves : ∀ x → fst (turn x) ≡ fst x
preserves _ = refl

moves : turn (true , true) ≡ (true , true) → ⊥
moves p = false≢true (cong snd p)

-- Transport the example to the actual decoded carrier, which may have
-- a different presentation. Nothing here requires Four to be a code.
module Realized {Code : Type₁} {El : Code → Type₀}
                (w : Public.Rep Code El Four) where
  Carrier = El (fst w)
  e = snd w

  action : Carrier ≃ Carrier
  action = compEquiv (compEquiv e exchange) (invEquiv e)

  observe : Carrier → Bool
  observe x = fst (fst e x)

  invariant : ∀ x → observe (fst action x) ≡ observe x
  invariant x = cong fst (secEq e (turn (fst e x)))

  mark : Carrier
  mark = invEq e (true , true)

  motion : fst action mark ≡ mark → ⊥
  motion p = moves (sym (cong turn (secEq e (true , true)))
            ∙ sym (secEq e (turn (fst e mark))) ∙ cong (fst e) p ∙ secEq e (true , true))
