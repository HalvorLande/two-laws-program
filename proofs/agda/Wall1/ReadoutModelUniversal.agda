{-# OPTIONS --safe --without-K #-}

-- Full predicate size. Separate a fixed binary method carrier from a
-- schema ranging over all carriers. No classifier is assumed for the
-- equivalence at the fixed carrier or for singleton observations.
module Wall1.ReadoutModelUniversal where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Agda.Builtin.Unit using (⊤; tt)
open import LawV2.SelfContainmentGenerativity using
  (⊥; ¬_; ⊥-elim; sym; trans; cong; Iso; iso; _⊎_; inl; inr; fzero; fsuc; fzero≠fsuc)
open Iso
open import Wall1.ActionBare using (first; last)
open import Wall1.ReadoutModel using (Bit)
open import Wall1.TransportLeibnizModel using (Head; Parametric; Classifier; module WithClassifier)
open import Wall1.DependentReplay using (Run; Natural)

-- At the computation point the two endpoints are definitionally equal.
-- Compare evidence supplied by two different methods y, z.
Action : Set₁
Action = (y : Bit) → Run y y

module At (X : Set) (u : X) where
  read : Action → Bit → X
  read β y = β y (λ _ → X) u

  Same : Action → Set
  Same β = ∀ y z → read β y ≡ read β z

  constant : (β : Action) → (∀ y → Natural (β y)) → Same β
  constant β n y z = trans (fix y) (sym (fix z))
    where
    fix : ∀ y → read β y ≡ u
    fix y = n y (λ _ → X) (λ _ → X) (λ _ _ → u) u

  NoChannel : Set₁
  NoChannel = (β : Action) → Same β

  Fixed : Set₁
  Fixed = (h : Head) → h X u ≡ u

  -- Only at this one observational fibre and seed.
  enough : Fixed → NoChannel
  enough f β y z = trans (f (λ Y → β y (λ _ → Y))) (sym (f (λ Y → β z (λ _ → Y))))

  -- Gate an arbitrary polymorphic endomap by the method. The
  -- predicate can be any family on the method carrier.
  gate : Head → Action
  gate h fzero Q d = d
  gate h (fsuc fzero) Q d = h (Q last) d

  necessary : NoChannel → Fixed
  necessary c h = c (gate h) last first

  unique : (∀ x → x ≡ u) → NoChannel
  unique h = enough (λ f → h (f X u))

-- If every external family on the index carrier is admitted to Use,
-- the identity family already forces all indices to equal the point.
full-use : ∀ (X : Set) (u : X) → ((D : X → Set) → D u → ∀ x → D x) →
           At.NoChannel X u
full-use X u use = At.unique X u (use (λ x → x ≡ u) refl)

terminal : At.NoChannel ⊤ tt
terminal = At.unique ⊤ tt (λ { tt → refl })

-- Asking for this exclusion at every observational fibre and seed
-- is equivalent to the global polymorphic identity principle.
All : Set₁
All = ∀ X u → At.NoChannel X u

forces : All → Parametric
forces c h X u = At.necessary X u (c X u) h

suffices : Parametric → All
suffices p X u = At.enough X u (λ h → p h X u)

-- Conditional extension to all carrier types and all predicates.
-- The classifier supplies actual enumerations. An action may use
-- this extra data. There is no claim of invariance under recoding
-- the *methods* themselves.
module Conditional (classify : Classifier) where
  module C = WithClassifier classify

  -- The conditional example already separates the two named methods.
  copy : ∀ y → At.read Bit first (At.gate Bit first C.act) y ≡ y
  copy fzero = refl
  copy (fsuc fzero) = C.moves

  impossible : ¬ At.Same Bit first (At.gate Bit first C.act)
  impossible h = fzero≠fsuc (trans (h first last) C.moves)

  -- For the uniform schema, methods come from any chosen carrier.
  -- The endpoint computation needs only its point fibre. Restricting
  -- the carrier to the point fibre of a motive gives the same schema.
  mark : (A : Set) → A → Bit
  mark A y with classify A
  ... | inl e = to e y
  ... | inr _ = first

  choose : Bit → Head
  choose fzero X u = u
  choose (fsuc fzero) X u = C.act X u

  β : (A : Set) → (y : A) → Run y y
  β A y Q = choose (mark A y) (Q y)

  recodes : (A : Set) (y : A) (Q D : A → Set) (e : Iso (Q y) (D y)) (x : Q y) →
            to e (β A y Q x) ≡ β A y D (to e x)
  recodes A y Q D e x with mark A y
  ... | fzero = refl
  ... | fsuc fzero = C.equivariant e x

  cancel : (A : Set) (y : A) (Q : A → Set) (x : Q y) → β A y Q (β A y Q x) ≡ x
  cancel A y Q x with mark A y
  ... | fzero = refl
  ... | fsuc fzero = C.involutive (Q y) x

  exact : ∀ y → At.read Bit first (β Bit) y ≡ mark Bit y
  exact y with mark Bit y
  ... | fzero = refl
  ... | fsuc fzero = C.moves

  onto : ∀ b → Σ Bit (λ y → mark Bit y ≡ b)
  onto b with classify Bit
  ... | inl e = from e b , to-from e b
  ... | inr h = ⊥-elim (h (iso (λ x → x) (λ x → x) (λ _ → refl) (λ _ → refl)))

  reads : ∀ b → Σ Bit (λ y → At.read Bit first (β Bit) y ≡ b)
  reads b with onto b
  ... | y , e = y , trans (exact y) e

  distinguishes : ¬ At.Same Bit first (β Bit)
  distinguishes h with reads first | reads last
  ... | y , p | z , q = fzero≠fsuc (trans (sym p) (trans (h y z) q))
