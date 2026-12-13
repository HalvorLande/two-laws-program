{-# OPTIONS --safe --without-K #-}

module Wall1.RoutesAction where

-- Compare two substitutions into the SAME generic outer action.
-- No proof of identity between the endpoint types is postulated.
open import Agda.Builtin.Equality using (_≡_; refl)
open import LawV2.SelfContainmentGenerativity using (Iso; iso)
open Iso
open import Wall1.DependentReplay as R
  using (Run; Natural; by-path; tr; ap; _∙_; sym; natural; extract; extract-β; represented)

private variable A : Set

-- One square for one predicate map. Only the inner comparison
-- is asked to act naturally, and only at this particular map.
module At {A : Set} {a b : A} (q : Run a b) where
  Map : (A → Set) → (A → Set) → Set
  Map F G = ∀ y → F y → G y

  Square : ∀ {F G} → Map F G → Set
  Square {F} {G} f = ∀ v → q G (f a v) ≡ f b (q F v)

  Reversible : Set₁
  Reversible = ∀ (F G : A → Set) (e : ∀ y → Iso (F y) (G y)) →
               Square {F} {G} (λ y → to (e y))

  module Outer (w : A → A) (D : A → Set) (p : ∀ y → D (w y) → D y) where
    F : A → Set
    F y = D (w y)
    first second : F a → D b
    first d = q D (p a d)
    second d = p b (q F d)

    Agree : Set
    Agree = ∀ d → first d ≡ second d

    natural-inner : Natural q → Agree
    natural-inner n = n F D p

    reversible : Reversible → (back : ∀ y → D y → F y) →
      (∀ y u → p y (back y u) ≡ u) → (∀ y u → back y (p y u) ≡ u) → Agree
    reversible n back r s = n F D (λ y → iso (p y) (back y) (r y) (s y))

    -- If the *old* outer response is exposed as a map on predicates
    -- by a natural transport, it is already reversible.
    from-outer : Reversible → (t : ∀ y → Run (w y) y) → (∀ y → Natural (t y)) →
                 (∀ y u → t y D u ≡ p y u) → Agree
    from-outer n t h e = reversible n back right left
      where
      path : ∀ y → w y ≡ y
      path y = extract (t y)
      reduce : ∀ y u → p y u ≡ tr D (path y) u
      reduce y u = sym (e y u) ∙ represented (t y) (h y) D u
      back : ∀ y → D y → F y
      back y = tr D (sym (path y))
      r : ∀ {x y} (c : x ≡ y) (u : D y) → tr D c (tr D (sym c) u) ≡ u
      r refl _ = refl
      s : ∀ {x y} (c : x ≡ y) (u : D x) → tr D (sym c) (tr D c u) ≡ u
      s refl _ = refl
      right = λ y u → reduce y (back y u) ∙ r (path y) u
      left = λ y u → ap (back y) (reduce y u) ∙ s (path y) u

-- If q already acts by a path, an arbitrary generic outer response
-- works. If both comparisons are paths, we have a two-dimensional
-- witness without any assumption of uniqueness of identities.
module Paths {A : Set} (w : A → A) (a : A) where
  module Over (D : A → Set) (p : ∀ y → D (w y) → D y) where
    agrees : ∀ {b} (q : a ≡ b) d →
             tr D q (p a d) ≡ p b (tr (λ y → D (w y)) q d)
    agrees refl _ = refl

  Face : (∀ y → w y ≡ y) → ∀ {b} → a ≡ b → Set
  Face p {b} q = (p a ∙ q) ≡ (ap w q ∙ p b)

  unit : ∀ {x y : A} (e : x ≡ y) → (e ∙ refl) ≡ e
  unit refl = refl

  canonical : (p : ∀ y → w y ≡ y) → ∀ {b} (q : a ≡ b) → Face p q
  canonical p refl = unit (p a)

  -- A family of witnesses is determined pointwise by its value on
  -- the reflexive change. No axiom identifying witnesses at one q.
  determined : (p : ∀ y → w y ≡ y) →
               (h k : ∀ {b} (q : a ≡ b) → Face p q) → h refl ≡ k refl →
               ∀ {b} (q : a ≡ b) → h q ≡ k q
  determined p h k e refl = e

-- Before imposing genericity, independent endpoint proofs need
-- not fit together. The discrepancy is measurable by ONE test.
module Edges {A : Set} {a b : A} (w : A → A) (q : a ≡ b)
             (l : w a ≡ a) (r : w b ≡ b) where
  left right : w a ≡ b
  left = l ∙ q
  right = ap w q ∙ r

  Fits : Set
  Fits = tr (λ y → w y ≡ y) q l ≡ r

  face : Fits → left ≡ right
  face h = general _ q r h
    where
    general : ∀ c (s : a ≡ c) (t : w c ≡ c) →
      tr (λ y → w y ≡ y) s l ≡ t → (l ∙ s) ≡ (ap w s ∙ t)
    general .a refl .l refl = Paths.unit w a l

  fits : left ≡ right → Fits
  fits h = general _ q r h
    where
    general : ∀ c (s : a ≡ c) (t : w c ≡ c) →
      (l ∙ s) ≡ (ap w s ∙ t) → tr (λ y → w y ≡ y) s l ≡ t
    general .a refl t e = sym (Paths.unit w a l) ∙ e

  first second : Run (w a) b
  first D d = tr D q (tr D l d)
  second D d = tr D r (tr (λ y → D (w y)) q d)

  private
    comp : (D : A → Set) {x y z : A} (s : x ≡ y) (t : y ≡ z) (d : D x) →
           tr D t (tr D s d) ≡ tr D (s ∙ t) d
    comp D refl t d = refl

    under : (D : A → Set) {x y : A} (s : x ≡ y) (d : D (w x)) →
            tr (λ z → D (w z)) s d ≡ tr D (ap w s) d
    under D refl d = refl

  outer : ∀ D d → first D d ≡ tr D left d
  outer D d = comp D l q d

  inner : ∀ D d → second D d ≡ tr D right d
  inner D d = ap (tr D r) (under D q d) ∙ comp D (ap w q) r d

  action : left ≡ right → ∀ D d → first D d ≡ second D d
  action e D d = outer D d ∙ ap (λ h → tr D h d) e ∙ sym (inner D d)

  read : extract first ≡ extract second → left ≡ right
  read e = sym (R.unique first left outer) ∙ e ∙ R.unique second right inner

  -- If both composites agree on the family z ↦ (w a = z) and
  -- reflexivity, compatibility of the two proofs is forced.
  necessary : extract first ≡ extract second → Fits
  necessary e = fits (read e)
