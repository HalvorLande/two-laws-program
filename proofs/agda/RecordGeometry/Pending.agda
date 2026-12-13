{-# OPTIONS --safe --cubical --guardedness #-}

module RecordGeometry.Pending where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (Bool; false; true; false≢true; _≟_; _⊕_; if_then_else_)
open import Cubical.Data.Empty.Base using (⊥)
import Cubical.Data.Empty as ⊥
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Relation.Nullary.Base using (Discrete; yes; no)

module Registry (Name : Type₀) (dec : Discrete Name) where
  Bits = Name → Bool

  put : Bits → Name → Bool → Bits
  put x i b j with dec j i
  ... | yes _ = b
  ... | no _ = x j

  here : ∀ x i b → put x i b i ≡ b
  here x i b with dec i i
  ... | yes _ = refl
  ... | no f = ⊥.rec (f refl)

  other : ∀ x i b j → (j ≡ i → ⊥) → put x i b j ≡ x j
  other x i b j apart with dec j i
  ... | yes p = ⊥.rec (apart p)
  ... | no _ = refl

  record View : Type₀ where
    constructor public-view
    field active route : Bits
  open View

  record State : Type₀ where
    constructor pending
    field view : View
          hidden : Bits
  open State public

  Fresh : State → Name → Type₀
  Fresh s i = active (view s) i ≡ false

  register : (s : State) (i : Name) → Bool → Fresh s i → State
  register (pending (public-view a r) x) i b _ =
    pending (public-view (put a i true) r) (put x i b)

  registered : ∀ s i b fresh → hidden (register s i b fresh) i ≡ b
  registered s i b fresh = here (hidden s) i b

  retained : ∀ s i b fresh j → (j ≡ i → ⊥) →
             hidden (register s i b fresh) j ≡ hidden s j
  retained s i b fresh j = other (hidden s) i b j

  -- A command chooses which continuation receives the result at close.
  -- The right requires a successful write of either choice, even when the
  -- previous route was different. An inactive slot refuses and stays put.
  designate : View → Name → Bool → Bool × View
  designate v i c = active v i ,
    (if active v i then public-view (active v) (put (route v) i c) else v)

  Right : View → Name → Type₀
  Right v i = ∀ c → (fst (designate v i c) ≡ true) × (route (snd (designate v i c)) i ≡ c)

  enabled : ∀ v i → active v i ≡ true → Right v i
  enabled v i p c = p ,
    (cong (λ b → route (if b then public-view (active v) (put (route v) i c) else v) i) p
      ∙ here (route v) i c)

  gain : ∀ s i b (fresh : Fresh s i) →
         (Right (view s) i → ⊥) × Right (view (register s i b fresh)) i
  gain s i b fresh = (λ r → false≢true (sym fresh ∙ fst (r false))) ,
    enabled (view (register s i b fresh)) i (here (active (view s)) i true)

  persists : ∀ s i b fresh j → (j ≡ i → ⊥) →
             Right (view s) j → Right (view (register s i b fresh)) j
  persists s i b fresh j apart r =
    enabled (view (register s i b fresh)) j (other (active (view s)) i true j apart ∙ fst (r false))

  -- Any local observation of this interface factors through the view.
  invisible : ∀ {A : Type₀} (observe : View → A) s i b c fresh →
              observe (view (register s i b fresh)) ≡ observe (view (register s i c fresh))
  invisible observe s i b c fresh = refl

  no-verdict : ∀ (v : View) (judge : Bits → Bool) x y → (judge x ≡ judge y → ⊥) →
               (check : View → Bool) → (∀ z → check (view (pending v z)) ≡ judge z) → ⊥
  no-verdict v judge x y differs check ok = differs (sym (ok x) ∙ ok y)

  -- Common close is a separate service with access to the hidden register.
  close : (Bits → Bool) → (s : State) → (∀ i → active (view s) i ≡ true) → Name → Bool × Bool
  close aggregate s ready i = route (view s) i , aggregate (hidden s)

module Pair where
  open Registry Bool _≟_

  initial : State
  initial = pending (public-view (λ _ → false) (λ _ → false)) (λ _ → false)

  both : Bool → Bool → State
  both x y = register (register initial false x refl) true y refl

  same : ∀ x y u v → view (both x y) ≡ view (both u v)
  same x y u v = refl

  realizes : ∀ (z : Bits) → hidden (both (z false) (z true)) ≡ z
  realizes z = funExt λ { false → refl ; true → refl }

  ready : ∀ x y i → View.active (view (both x y)) i ≡ true
  ready x y false = refl
  ready x y true = refl

  parity : ∀ x y i → snd (close (λ z → z false ⊕ z true) (both x y) (ready x y) i) ≡ x ⊕ y
  parity x y i = refl

  chosen : Bool → Bool → Bool → State
  chosen x y c = pending (snd (designate (view (both x y)) false c)) (hidden (both x y))

  routed : ∀ x y c → close (λ z → z false ⊕ z true) (chosen x y c) (ready x y) false
                     ≡ (c , x ⊕ y)
  routed x y c = refl
