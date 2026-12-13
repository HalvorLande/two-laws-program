{-# OPTIONS --safe --without-K #-}

module Wall1.AdjointIndependence where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.SelfContainmentGenerativity using (¬_)

-- The index projection Γ × Bool → Γ has a chosen section. Its pullback
-- on families is constant extension. This models the split substitution
-- equation alone, not initiality of the B3 owner or its dependent use rule.
-- A right adjoint at a singleton base is precisely a meet of two values.
-- Reversing the order makes the same test ask for a left adjoint.

record Poset : Set₁ where
  infix 4 _≤_
  field
    Obj : Set
    _≤_ : Obj → Obj → Set
    unit : ∀ x → x ≤ x
    compose : ∀ {x y z} → x ≤ y → y ≤ z → x ≤ z
    antisym : ∀ {x y} → x ≤ y → y ≤ x → x ≡ y
    thin : ∀ {x y} (p q : x ≤ y) → p ≡ q

op : Poset → Poset
op P = record
  { Obj = Obj
  ; _≤_ = λ x y → y ≤ x
  ; unit = unit
  ; compose = λ f g → compose g f
  ; antisym = λ f g → antisym g f
  ; thin = thin
  }
  where open Poset P

record Right (P : Poset) : Set where
  open Poset P
  field
    reduce : (Bool → Obj) → Obj
    transpose : ∀ X b → (∀ i → b ≤ X i) → b ≤ reduce X
    evaluate : ∀ X b → b ≤ reduce X → ∀ i → b ≤ X i

  -- Both triangle identities and naturality squares commute by thinness.
  monotone : ∀ X Y → (∀ i → X i ≤ Y i) → reduce X ≤ reduce Y
  monotone X Y xy = transpose Y (reduce X)
    (λ i → compose (evaluate X (reduce X) (unit _) i) (xy i))

Left : Poset → Set
Left P = Right (op P)

module Families (P : Poset) where
  open Poset P

  Ext : Set → Set
  Ext Γ = Σ Γ (λ _ → Bool)

  reindex : ∀ {Γ} → (Γ → Obj) → Ext Γ → Obj
  reindex B z = B (fst z)

  section : ∀ {Γ} → (Ext Γ → Obj) → Γ → Obj
  section X g = X (g , false)

  split : ∀ {Γ} (B : Γ → Obj) → section (reindex B) ≡ B
  split B = refl

  -- Either adjunction at a point (use op P for the left one) gives
  -- pointwise transposition over every Γ, stable under all base changes.
  module Extend (R : Right P) where
    open Right R
    quantify : ∀ {Γ} → (Ext Γ → Obj) → Γ → Obj
    quantify X g = reduce (λ i → X (g , i))

    forward : ∀ {Γ} (B : Γ → Obj) (X : Ext Γ → Obj) →
              (∀ z → reindex B z ≤ X z) → ∀ g → B g ≤ quantify X g
    forward B X h g = transpose (λ i → X (g , i)) (B g) (λ i → h (g , i))

    backward : ∀ {Γ} (B : Γ → Obj) (X : Ext Γ → Obj) →
               (∀ g → B g ≤ quantify X g) → ∀ z → reindex B z ≤ X z
    backward B X h (g , i) = evaluate (λ j → X (g , j)) (B g) (h g) i

    base-change : ∀ {Γ Δ} (σ : Δ → Γ) (X : Ext Γ → Obj) →
                  quantify (λ z → X (σ (fst z) , snd z)) ≡ (λ d → quantify X (σ d))
    base-change σ X = refl

  -- Stronger premise: every family can be extended from the chosen
  -- point. This is the pointwise comparison π* c* X ≤ X for every X,
  -- not the mere act of asking for a section. On the FULL Bool-indexed
  -- family category arbitrary pairs occur, so this forces all objects
  -- equal. The same reasoning does not apply to a singleton index.
  UniformUse : Set
  UniformUse = (X : Bool → Obj) → ∀ i → X false ≤ X i

  compare : UniformUse → ∀ a b → a ≤ b
  compare use a b = use (λ { false → a ; true → b }) true

  collapse : UniformUse → ∀ a b → a ≡ b
  collapse use a b = antisym (compare use a b) (compare use b a)

  use-right : UniformUse → Right P
  Right.reduce (use-right use) X = X false
  Right.transpose (use-right use) X b h = h false
  Right.evaluate (use-right use) X b h i = compose h (use X i)

  use-left : UniformUse → Left P
  Right.reduce (use-left use) X = X false
  Right.transpose (use-left use) X b h = h false
  Right.evaluate (use-left use) X b h i = compose (compare use (X i) (X false)) h

-- A three-element fork has meets but the two tips have no common upper bound.
data Fork : Set where
  root red blue : Fork

data Below : Fork → Fork → Set where
  least : ∀ {x} → Below root x
  rr : Below red red
  bb : Below blue blue

V : Poset
V = record
  { Obj = Fork
  ; _≤_ = Below
  ; unit = λ { root → least ; red → rr ; blue → bb }
  ; compose = λ { least _ → least ; rr p → p ; bb p → p }
  ; antisym = λ { least least → refl ; rr rr → refl ; bb bb → refl }
  ; thin = λ { least least → refl ; rr rr → refl ; bb bb → refl }
  }

meet : Fork → Fork → Fork
meet red red = red
meet blue blue = blue
meet _ _ = root

greatest : ∀ {x a b} → Below x a → Below x b → Below x (meet a b)
greatest least _ = least
greatest rr rr = rr
greatest bb bb = bb

lower : ∀ a b → Σ (Below (meet a b) a) (λ _ → Below (meet a b) b)
lower root _ = least , least
lower red root = least , least
lower red red = rr , rr
lower red blue = least , least
lower blue root = least , least
lower blue red = least , least
lower blue blue = bb , bb

right-only : Right V
Right.reduce right-only X = meet (X false) (X true)
Right.transpose right-only X b h = greatest (h false) (h true)
Right.evaluate right-only X b h false = Poset.compose V h (fst (lower (X false) (X true)))
Right.evaluate right-only X b h true = Poset.compose V h (snd (lower (X false) (X true)))

tips : Bool → Fork
tips false = red
tips true = blue

no-left : ¬ Left V
no-left L = impossible (bounds false) (bounds true)
  where
    open Right L
    bounds = evaluate tips (reduce tips) (Poset.unit V _)
    impossible : ∀ {x} → Below red x → ¬ Below blue x
    impossible rr ()

left-only : Left (op V)
left-only = right-only

no-right : ¬ Right (op V)
no-right = no-left

-- Even the model with the right adjoint fails the stronger premise.
no-uniform-use : ¬ Families.UniformUse V
no-uniform-use use = no-left (Families.use-left V use)

-- The chosen section is not an inverse on arbitrary families.
nonconstant : ¬ (Families.reindex V (Families.section V (λ z → tips (snd z))) (false , true)
                 ≡ tips true)
nonconstant ()

-- On the discrete two-point poset the mixed pair has neither bound.
data Same : Bool → Bool → Set where
  ff : Same false false
  tt : Same true true

discrete : Poset
discrete = record
  { Obj = Bool
  ; _≤_ = Same
  ; unit = λ { false → ff ; true → tt }
  ; compose = λ { ff p → p ; tt p → p }
  ; antisym = λ { ff ff → refl ; tt tt → refl }
  ; thin = λ { ff ff → refl ; tt tt → refl }
  }

neither-right : ¬ Right discrete
neither-right R = impossible (bounds false) (bounds true)
  where
    open Right R
    bounds = evaluate (λ i → i) (reduce (λ i → i)) (Poset.unit discrete _)
    impossible : ∀ {x} → Same x false → ¬ Same x true
    impossible ff ()

neither-left : ¬ Left discrete
neither-left L = impossible (bounds false) (bounds true)
  where
    open Right L
    bounds = evaluate (λ i → i) (reduce (λ i → i)) (Poset.unit discrete _)
    impossible : ∀ {x} → Same false x → ¬ Same true x
    impossible ff ()
