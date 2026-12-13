{-# OPTIONS --safe --without-K #-}

module Wall1.HandoffControls where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Agda.Builtin.Unit using (⊤; tt)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Wall1.HandoffRepresentation

-- Each experiment is on one allowed parameter context. Its substitutions
-- change a visible bit and act on a hidden tag. The late challenge x is
-- answered by b xor x. Two visible settings are observationally distinct.
data Empty : Set where

infixr 6 _+_
_+_ : Bool → Bool → Bool
false + y = y
true + false = true
true + true = false

plus-unit : ∀ b → b + false ≡ b
plus-unit false = refl
plus-unit true = refl

plus-assoc : ∀ x y z → (x + y) + z ≡ x + y + z
plus-assoc false y z = refl
plus-assoc true false z = refl
plus-assoc true true false = refl
plus-assoc true true true = refl

distinguish : ∀ {a b} → (∀ x → a + x ≡ b + x) → a ≡ b
distinguish {a} {b} h = sym (plus-unit a) ∙ h false ∙ plus-unit b

-- Directions agree with composition of endomorphisms of the hidden tag.
record Tags : Set₁ where
  field
    T : Set
    e : T
    mul : T → T → T
    l : ∀ t → mul e t ≡ t
    r : ∀ t → mul t e ≡ t
    a : ∀ x y z → mul (mul x y) z ≡ mul x (mul y z)

module Trial (tags : Tags) where
  open Tags tags
  Arrow = Σ Bool (λ _ → T)

  compose : Arrow → Arrow → Arrow
  compose (b , t) (c , s) = b + c , mul t s

  C : Scope
  Scope.Obj C = ⊤
  Scope.Hom C _ _ = Arrow
  Scope.id C = false , e
  Scope._∘_ C = compose
  Scope.left C (b , t) rewrite l t = refl
  Scope.right C (b , t) rewrite plus-unit b | r t = refl
  Scope.assoc C (b , t) (c , s) (d , u) rewrite plus-assoc b c d | a t s u = refl
  Scope.Eligible C _ = ⊤

  F : Responses C
  Responses.R F _ = Bool
  Responses._[_] F b (c , _) = b + c
  Responses.unit F b = plus-unit b
  Responses.action F b (c , _) (d , _) = sym (plus-assoc b c d)

  open Test C F public
  open From {H = tt} false public

  cover : Covers {H = tt} false
  cover b = (b , e) , refl

  open Covered cover public

  -- A normalizer must absorb every retagging on its right.
  absorbs : (n : Arrow) → Normalize n → ∀ t → snd n ≡ mul (snd n) t
  absorbs n N t = sym (r (snd n)) ∙ cong snd
    (Normalize.merges N (false , e) (false , t) refl)

  -- If a correct representative is available it is a left zero.
  constant : (t : T) → (∀ s → mul t s ≡ t) → Normalize (false , t)
  Normalize.keeps (constant t h) = refl
  Normalize.merges (constant t h) (b , x) (.b , y) refl =
    cong (b ,_) (h x ∙ sym (h y))

  -- With no hidden distinction the old context itself represents.
  old : ((x y : T) → x ≡ y) → Represents tt
  Represents.licensed (old h) = tt
  Represents.eval (old h) = false
  Represents.all (old h) = cover
  Represents.unique (old h) (b , x) (.b , y) refl = cong (b ,_) (h x y)

-- A. Every requested behavior has an old program and the observations
-- respect all the substitutions, yet no stable choice of old programs.
module Flip where
  group : Tags
  group = record { T = Bool ; e = false ; mul = _+_ ; l = λ _ → refl
                 ; r = plus-unit ; a = plus-assoc }
  open Trial group public

  impossible : ∀ t → t ≡ t + true → Empty
  impossible false ()
  impossible true ()

  no-normal : ∀ n → Normalize n → Empty
  no-normal n N = impossible (snd n) (absorbs n N true)

  no-representation : Represents tt → Empty
  no-representation p = no-normal _ (normalize (required p))

-- B. Allow erasure of the tag. The endomap normalizes and hence gives
-- stable preparations. There is no splitting in the declared scope.
module Erase where
  data Tag : Set where
    keep reset : Tag

  then-tag : Tag → Tag → Tag
  then-tag keep y = y
  then-tag reset y = reset

  tags : Tags
  Tags.T tags = Tag
  Tags.e tags = keep
  Tags.mul tags = then-tag
  Tags.l tags t = refl
  Tags.r tags keep = refl
  Tags.r tags reset = refl
  Tags.a tags keep y z = refl
  Tags.a tags reset y z = refl

  open Trial tags public

  clears : Normalize (false , reset)
  clears = constant reset (λ _ → refl)

  module Stable = Normal clears

  no-split : ∀ x y → then-tag x y ≡ keep → then-tag y x ≡ then-tag (then-tag y x) reset → Empty
  no-split keep keep refl ()
  no-split keep reset () _
  no-split reset y () _

  no-compression : Compression tt → Empty
  no-compression c = no-split (snd pack) (snd unpack) (cong snd round)
    (absorbs _ (normalize c) reset)
    where open Compression c

  no-representation : Represents tt → Empty
  no-representation p = no-compression (required p)

-- C. A transparent control without any hidden tag.
module Single where
  trivial : Tags
  trivial = record { T = ⊤ ; e = tt ; mul = λ _ _ → tt
                   ; l = λ _ → refl ; r = λ _ → refl ; a = λ _ _ _ → refl }
  open Trial trivial public

  answered : Represents tt
  answered = old (λ _ _ → refl)
