{-# OPTIONS --safe --cubical --guardedness #-}

module Wall1.SetBarrier where

-- A bound independent of search time, cost, candidate order and depth.
-- The object level contains small types only. The classifier is external.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels using (isSetΠ; isSetΣ; isSetRetract)
open import Cubical.Foundations.Equiv using (_≃_; invEq; secEq)
open import Cubical.Data.W.W using (W; sup-W)
open import Cubical.Data.Unit using (Unit; isSetUnit)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Data.Bool.Base using (true)
open import Cubical.Data.Bool.Properties using (false≢true)
open import Cubical.HITs.S1.Base using (S¹; base; loop)
open import Wall1.FixedJet using (cover; flips)

-- It suffices to contract the loops in the particular fiber we visit.
private
  Flat : {A : Type₀} → A → Type₀
  Flat x = (p : x ≡ x) → p ≡ refl

  flat-pair : {A : Type₀} {B : A → Type₀} (x : A) (y : B x) →
              isSet A → Flat y → Flat {Σ A B} (x , y)
  flat-pair {B = B} x y h k p = collapse (cong fst p) (λ i → snd (p i))
    where
      Goal : x ≡ x → Type₀
      Goal q = (r : PathP (λ i → B (q i)) y y) →
        Path (Path (Σ _ B) (x , y) (x , y)) (λ i → q i , r i) refl
      collapse : (q : x ≡ x) → Goal q
      collapse q = subst Goal (h x x refl q) (λ r i j → x , k r i j)

module Trees {S : Type₀} (P : S → Type₀) (h : isSet S) where
  private
    T = W S P
    Layer = Σ[ s ∈ S ] (P s → T)

    peel : T → Layer
    peel (sup-W s f) = s , f

    make : Layer → T
    make (s , f) = sup-W s f

    η : (t : T) → make (peel t) ≡ t
    η (sup-W s f) = refl

    flat : (t : T) → Flat t
    flat (sup-W s f) p =
      sym (λ i j → η (p j) i) ∙
      cong (cong make) (flat-pair {B = λ z → P z → T} s f h
        (λ q i j a → flat (f a) (λ t → q t a) i j) (cong peel p))

  tree-set : isSet (W S P)
  tree-set x y = J (λ z p → (q : x ≡ z) → p ≡ q) (λ q → sym (flat x q))

-- Permit even arbitrary set seeds, arbitrary small branching at a node,
-- dependent totals, sections, identity formation and re-presentation.
data Built : Type₀ → Type₁ where
  seed : {X : Type₀} → isSet X → Built X
  total : {X : Type₀} {Y : X → Type₀} → Built X → ((x : X) → Built (Y x)) → Built (Σ X Y)
  sections : {X : Type₀} {Y : X → Type₀} → Built X → ((x : X) → Built (Y x)) →
             Built ((x : X) → Y x)
  paths : {X : Type₀} → Built X → (x y : X) → Built (x ≡ y)
  trees : {S : Type₀} → Built S → (P : S → Type₀) → Built (W S P)
  rename : {X Y : Type₀} → X ≃ Y → Built X → Built Y

founding : Built Unit
founding = seed isSetUnit

preserved : {X : Type₀} → Built X → isSet X
preserved (seed h) = h
preserved (total a b) = isSetΣ (preserved a) λ x → preserved (b x)
preserved (sections a b) = isSetΠ λ x → preserved (b x)
preserved (paths a x y) = isProp→isSet (preserved a x y)
preserved (trees a p) = Trees.tree-set p (preserved a)
preserved (rename e a) = isSetRetract (invEq e) (fst e) (secEq e) (preserved a)

no-motion : {X : Type₀} → Built X → (Y : X → Type₀) (x : X)
            (p : x ≡ x) (v : Y x) → subst Y p v ≡ v
no-motion a Y x p v = cong (λ q → subst Y q v) (preserved a x x p refl) ∙ transportRefl v

no-circle : Built S¹ → ⊥
no-circle a = false≢true (sym flips ∙ no-motion a cover base loop true)
