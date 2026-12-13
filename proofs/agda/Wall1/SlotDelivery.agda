{-# OPTIONS --safe --without-K #-}

module Wall1.SlotDelivery where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.SelfContainmentGenerativity
  using (⊥; ⊥-elim; ¬_; _×_; _,_; sym; trans; cong; Injective; Iso; iso)
open Iso
open _×_ using (proj₁; proj₂)

-- Coordinate sets describe an open request. No ordering or finiteness
-- of the sets is assumed. Generic answers must commute with substitutions
-- of values. Universes here are external to the founding calculus.
module Slots (I J : Set) where
  Program : Set₁
  Program = (A : Set) → (I → A) → J → A

  Uniform : Program → Set₁
  Uniform f = (A B : Set) (h : A → B) (v : I → A) (j : J) →
                f B (λ i → h (v i)) j ≡ h (f A v j)

  select : Program → J → I
  select f = f I (λ i → i)

  run : (J → I) → Program
  run s A v j = v (s j)

  natural : (s : J → I) → Uniform (run s)
  natural s A B h v j = refl

  represented : (f : Program) → Uniform f → ∀ A v j → f A v j ≡ run (select f) A v j
  represented f law A v j = law I A v (λ i → i) j

  unique : (f : Program) → (s : J → I) → (∀ A v j → f A v j ≡ run s A v j) →
           ∀ j → select f j ≡ s j
  unique f s ok j = ok I (λ i → i) j

  -- With a uniform readback, just the generic successful recovery
  -- implies that the output positions cover the input positions.
  module Lossless (f : Program) (d : (A : Set) → (J → A) → I → A)
                  (law : (A B : Set) (h : A → B) (v : J → A) (i : I) →
                          d B (λ j → h (v j)) i ≡ h (d A v i))
                  (ok : (i : I) → d I (select f) i ≡ i) where
    index : I → J
    index = d J (λ j → j)

    section : ∀ i → select f (index i) ≡ i
    section i = trans (sym (law J I (select f) (λ j → j) i)) (ok i)

    injective : Injective index
    injective {u} {v} p = trans (sym (section u)) (trans (cong (select f) p) (section v))

-- Two different formal variables in a generic context. They are
-- substitution sites, not a closed two-point data type in the object theory.
data Variable : Set where old shared : Variable

different : ¬ (old ≡ shared)
different ()

Pair : Set → Set
Pair X = X × X

map : {A B : Set} → (A → B) → Pair A → Pair B
map h (x , y) = h x , h y

pair : {A : Set} {p q : Pair A} → proj₁ p ≡ proj₁ q → proj₂ p ≡ proj₂ q → p ≡ q
pair refl refl = refl

-- Across (i,j) to (j,k), the first output is the common occurrence j.
-- The previous i must remain recoverable by the recipient, from its
-- resulting pair ALONE. No forward operation is part of the contract.
Read : Set₁
Read = (A : Set) → Pair A → A

Uniform : Read → Set₁
Uniform d = (A B : Set) (h : A → B) (p : Pair A) → d B (map h p) ≡ h (d A p)

second : Read
second A p = proj₂ p

valid : Uniform second
valid A B h p = refl

module Request (d : Read) where
  Answers : ∀ {A} → Pair A → Pair A → Set
  Answers {A} p q = (proj₁ q ≡ proj₂ p) × (d A q ≡ proj₁ p)

  -- One generic trial suffices. No chosen recipient in any concrete
  -- carrier, no presumed second request and no invertibility axiom.
  Generic : Set
  Generic = Σ (Pair Variable) (Answers (old , shared))

  assignment : {A : Set} → Pair A → Variable → A
  assignment p old = proj₁ p
  assignment p shared = proj₂ p

  module Solved (law : Uniform d) (trial : Generic) where
    evaluation : (A : Set) (p : Pair A) → d A p ≡ assignment p (d Variable (old , shared))
    evaluation A p = law Variable A (assignment p) (old , shared)

    -- If the only readback selected the first target coordinate,
    -- the generic agreement and recovery equations would identify i and j.
    index : d Variable (old , shared) ≡ shared
    index with d Variable (old , shared) in e
    ... | shared = refl
    ... | old = ⊥-elim (different (trans (sym (_×_.proj₂ (snd trial)))
        (trans (evaluation Variable (fst trial))
          (trans (cong (assignment (fst trial)) e) (_×_.proj₁ (snd trial))))))

    forced-read : ∀ A (p : Pair A) → d A p ≡ proj₂ p
    forced-read A p = trans (evaluation A p) (cong (assignment p) index)

    -- This also proves that an independently provided implementation
    -- needs no forward naturality premise, even at repeated inputs.
    forced : ∀ {A} (p q : Pair A) → Answers p q → q ≡ (proj₂ p , proj₁ p)
    forced {A} p q (common , kept) = pair common (trans (sym (forced-read A q)) kept)

    answer : ∀ {A} (p : Pair A) → Σ (Pair A) (Answers p)
    answer {A} p = (proj₂ p , proj₁ p) , refl , forced-read A (proj₂ p , proj₁ p)

    action : (A : Set) → Iso (Pair A) (Pair A)
    action A = iso (λ p → fst (answer p)) (λ p → fst (answer p))
                   (λ p → refl) (λ p → refl)

    commutes : ∀ A B (h : A → B) p → to (action B) (map h p) ≡ map h (to (action A) p)
    commutes A B h p = refl

    -- Changing the first input independently leaves the common
    -- occurrence fixed and varies precisely the other target value.
    independent : ∀ {A} (x x′ y : A) → ¬ (x ≡ x′) →
      (proj₁ (to (action A) (x , y)) ≡ proj₁ (to (action A) (x′ , y))) ×
      ¬ (proj₂ (to (action A) (x , y)) ≡ proj₂ (to (action A) (x′ , y)))
    independent x x′ y ne = refl , ne

-- The specification is satisfiable. This is an explicit realization
-- by the existing projections. Its uniqueness above is the force claim.
trial : Request.Generic second
trial = (shared , old) , refl , refl

module Canonical = Request.Solved second valid trial

-- A third private field changes the answer. The owner keeps the old
-- record and the two visible slots agree even on previously distinct
-- inputs. These functions commute with every substitution of values.
module Extra where
  record Stored (X : Set) : Set where
    constructor store
    field
      visible : Pair X
      saved : X
  open Stored public

  send : {X : Set} → Pair X → Stored X
  send (x , y) = store (y , y) x

  natural : ∀ {A B : Set} (h : A → B) (p : Pair A) →
    send (map h p) ≡ store (map h (visible (send p))) (h (saved (send p)))
  natural h p = refl

  common : ∀ {X} (p : Pair X) → proj₁ (visible (send p)) ≡ proj₂ p
  common p = refl

  recover : ∀ {X} (p : Pair X) → saved (send p) ≡ proj₁ p
  recover p = refl

  hidden : ∀ {X} (x x′ y : X) → visible (send (x , y)) ≡ visible (send (x′ , y))
  hidden x x′ y = refl
