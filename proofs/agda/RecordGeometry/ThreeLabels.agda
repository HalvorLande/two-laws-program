{-# OPTIONS --safe --without-K #-}
module RecordGeometry.ThreeLabels where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_)

data Empty : Set where

absurd : ∀ {A : Set} → Empty → A
absurd ()

neq : true ≡ false → Empty
neq ()

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

chain : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
chain refl e = e

-- A finite search may either return an example or refute every example.
data Search {X : Set} (P : X → Set) : Set where
  hit : (x : X) → P x → Search P
  miss : (∀ x → P x → Empty) → Search P

data Region : Set where
  inside added outside : Region

left right : Region → Bool
left inside = true
left added = false
left outside = false
right inside = true
right added = true
right outside = false

onto : {X : Set} → (X → Region) → Set
onto {X} f = (r : Region) → Σ X (λ x → f x ≡ r)

-- An arbitrary register on X, and a family of queries on its
-- three-label images. Responses are extensional by explicit hypothesis.
module Reduce
  (X R : Set)
  (test : (X → Bool) → Bool)
  (image : (X → Region) → R)
  (ask : R → (Region → Bool) → Bool)
  (ext : ∀ a b → (∀ x → a x ≡ b x) → test a ≡ test b)
  (zero : test (λ _ → false) ≡ false)
  (one : test (λ _ → true) ≡ true)
  (pull : ∀ f → onto f → ∀ u → test (λ x → u (f x)) ≡ ask (image f) u)
  (mono3 : ∀ r → ask r left ≡ true → ask r right ≡ true)
  (search : (f : X → Region) (r : Region) → Search {X} (λ x → f x ≡ r))
  where

  -- Compare the inside region with its enlargement by the added region.
  lift3 : (f : X → Region) →
          test (λ x → left (f x)) ≡ true → test (λ x → right (f x)) ≡ true
  lift3 f yes with search f inside | search f added | search f outside
  ... | miss no | _ | _ = absurd (neq (chain (sym yes)
       (chain (ext (λ x → left (f x)) (λ _ → false) absent) zero)))
    where
      absent : ∀ x → left (f x) ≡ false
      absent x with f x in eq
      ... | inside = absurd (no x eq)
      ... | added = refl
      ... | outside = refl
  ... | hit i hi | miss no | _ = chain
      (ext (λ x → right (f x)) (λ x → left (f x)) same) yes
    where
      same : ∀ x → right (f x) ≡ left (f x)
      same x with f x in eq
      ... | inside = refl
      ... | added = absurd (no x eq)
      ... | outside = refl
  ... | hit i hi | hit j hj | miss no = chain
      (ext (λ x → right (f x)) (λ _ → true) full) one
    where
      full : ∀ x → right (f x) ≡ true
      full x with f x in eq
      ... | inside = refl
      ... | added = refl
      ... | outside = absurd (no x eq)
  ... | hit i hi | hit j hj | hit k hk =
      chain (pull f surj right) (mono3 (image f) (chain (sym (pull f surj left)) yes))
    where
      surj : onto f
      surj inside = i , hi
      surj added = j , hj
      surj outside = k , hk

  region : Bool → Bool → Region
  region true _ = inside
  region false true = added
  region false false = outside

  projectL : ∀ a b → left (region a b) ≡ a
  projectL true b = refl
  projectL false true = refl
  projectL false false = refl

  projectR : ∀ a b → (a ≡ true → b ≡ true) → right (region a b) ≡ b
  projectR true b incl = sym (incl refl)
  projectR false true incl = refl
  projectR false false incl = refl

  monotone : ∀ a b → (∀ x → a x ≡ true → b x ≡ true) →
             test a ≡ true → test b ≡ true
  monotone a b incl yes =
    chain (ext b (λ x → right (f x)) (λ x → sym (projectR (a x) (b x) (incl x))))
      (lift3 f (chain (ext (λ x → left (f x)) a (λ x → projectL (a x) (b x))) yes))
    where
      f : X → Region
      f x = region (a x) (b x)
