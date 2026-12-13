{-# OPTIONS --safe --without-K #-}

module Wall1.OwnerExtension where

-- External semantics of FirstStep. An old motive P can be used at a
-- new point x by reading it at p x. This makes no assumption about
-- which private acts can be integrated by a particular verifier.
open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.SelfContainmentGenerativity
  using (tt; ⊥; cong; subst; sym; trans)
open import Wall1.FirstStep
  using (Response; Contraction; use-forces-contraction; contraction-gives-response;
         separating-family)
open Response

private
  cancel : {A : Set} (P : A → Set) {x y : A} (h : x ≡ y) (b : P y) →
           subst P h (subst P (sym h) b) ≡ b
  cancel P refl b = refl

module Projection {A E : Set} (p : E → A) (e : E) (a : A) (point : a ≡ p e) where
  pull : (A → Set) → E → Set
  pull P x = P (p x)

  seed : (P : A → Set) → P a → pull P e
  seed P = subst P point

  -- The old family is still an input to the request. No decision
  -- procedure for recognizing which families factor through p is used.
  record Inherited : Set₁ where
    field
      run  : (P : A → Set) → P a → (x : E) → pull P x
      beta : (P : A → Set) (b : P a) → run P b e ≡ seed P b
  open Inherited

  -- Exact criterion even before assuming a response on A. Only the
  -- points in the image must be connected to the old center.
  Image : Set
  Image = (x : E) → a ≡ p x

  necessary : Inherited → Image
  necessary r = run r (λ z → a ≡ z) refl

  sufficient : Image → Inherited
  run (sufficient h) P b x = subst P (h x) (subst P (sym (h e)) (seed P b))
  beta (sufficient h) P b = cancel P (h e) (seed P b)

  -- Replay the actual old implementation. Its computation at the
  -- specified point follows by path induction, even for a non-strict p.
  replay : Response A a → Inherited
  run (replay old) P b x = use old P b (p x)
  beta (replay old) P b = at-point point
    where
    at-point : {z : A} (q : a ≡ z) → use old P b z ≡ subst P q b
    at-point refl = compute old P b

  module Extend (r : Inherited) where
    -- Demand one response to all small motives on E. It must agree
    -- pointwise on inherited requests, including the computation at e.
    Test : Response E e → (P : A → Set) → P a → E → Set
    Test new P b x = use new (pull P) (seed P b) x ≡ run r P b x

    base : (new : Response E e) (P : A → Set) (b : P a) → Test new P b e
    base new P b = trans (compute new (pull P) (seed P b)) (sym (beta r P b))

    record Full : Set₁ where
      field
        answer : Response E e
        agrees : (P : A → Set) (b : P a) (x : E) → Test answer P b x
        at-base : (P : A → Set) (b : P a) → agrees P b e ≡ base answer P b
    open Full

    -- The agreement itself is an allowed dependent motive. The new
    -- computation law at that motive gives the higher equality at e.
    compatible : Response E e → Full
    answer (compatible new) = new
    agrees (compatible new) P b = use new (Test new P b) (base new P b)
    at-base (compatible new) P b = compute new (Test new P b) (base new P b)

    requires : Full → Contraction E e
    requires t = use-forces-contraction (use (answer t))

    construct : Contraction E e → Full
    construct h = compatible (contraction-gives-response h)

-- A private context can be an index of the operation. Each context
-- can even change the owner and the projection. All branch witnesses
-- below are supplied as functions, without any choice principle.
module Fibers {A B : Set} {a : A} (old : Response A a)
              (E : B → Set) (e : (y : B) → E y)
              (p : (y : B) → E y → A) (point : (y : B) → a ≡ p y (e y)) where
  module At (y : B) where
    open Projection (p y) (e y) a (point y) public
    open Extend (replay old) public

  inherited : (y : B) → At.Inherited y
  inherited y = At.replay y old

  all : ((y : B) → Contraction (E y) (e y)) → (y : B) → At.Full y
  all h y = At.construct y (h y)

  each : ((y : B) → At.Full y) → (y : B) → Contraction (E y) (e y)
  each r y = At.requires y (r y)

module Private {A : Set} {a : A} (old : Response A a) where
  -- The same owner in each context. The two distinct Boolean choices
  -- below can both instantiate this family without being identified.
  module External (B : Set) where
    module F = Fibers {B = B} old (λ _ → A) (λ _ → a) (λ _ x → x) (λ _ → refl)

    preserved : (y : B) → F.At.Full y
    preserved y = F.At.compatible y old

  -- Instead let the eliminator range over the whole product, with
  -- one chosen point for the entire owner.
  module Product (B : Set) (b : B) where
    Carrier = Σ A (λ _ → B)
    module P = Projection {E = Carrier} fst (a , b) a refl
    module F = P.Extend (P.replay old)

    invisible : (P₀ : A → Set) (c : P₀ a) (x : A) (y z : B) →
      P.Inherited.run (P.replay old) P₀ c (x , y) ≡
      P.Inherited.run (P.replay old) P₀ c (x , z)
    invisible P₀ c x y z = refl

    only-if : F.Full → Contraction B b
    only-if r y = cong snd (F.requires r (a , y))

    if-contractible : Contraction B b → F.Full
    if-contractible h = F.construct (λ { (x , y) → pair (center x) (h y) })
      where
      center : Contraction A a
      center = use-forces-contraction (use old)
      pair : {x : A} {y : B} → a ≡ x → b ≡ y → _≡_ {A = Carrier} (a , b) (x , y)
      pair refl refl = refl

  module Outside = External Bool
  module Inside = Product Bool false

  -- One new motive already suffices to witness failure.
  separates : Inside.Carrier → Set
  separates t = separating-family (snd t)

  impossible : Inside.F.Full → ⊥
  impossible r = use (Inside.F.Full.answer r) separates tt (a , true)
