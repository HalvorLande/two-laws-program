{-# OPTIONS --safe --without-K #-}
module StreamA.ComparisonPort where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)

data Void : Set where

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl p = p

cong : ∀ {A B : Set} (f : A → B) {x y} → x ≡ y → f x ≡ f y
cong f refl = refl

flip : Bool → Bool
flip true = false
flip false = true

apart : ∀ b → b ≡ flip b → Void
apart true ()
apart false ()

-- A readable code for every invariant answer needs two distinct
-- messages per answer if the wire transform has no fixed point.
module Bound {X M Y : Set} (c : X → X) (d : M → M)
             (q : X → Y) (wire : X → M) (decode : M → Y)
             (rep : Y → X) (onto : ∀ y → q (rep y) ≡ y)
             (stable : ∀ x → q (c x) ≡ q x)
             (correct : ∀ x → decode (wire x) ≡ q x)
             (natural : ∀ x → wire (c x) ≡ d (wire x))
             (free : ∀ m → m ≡ d m → Void) where
  code : Y → Bool → M
  code y false = wire (rep y)
  code y true = d (wire (rep y))

  read : ∀ y b → decode (code y b) ≡ y
  read y false = trans (correct (rep y)) (onto y)
  read y true = trans (cong decode (sym (natural (rep y))))
    (trans (correct (c (rep y))) (trans (stable (rep y)) (onto y)))

  inject : ∀ y b z a → code y b ≡ code z a → Σ (y ≡ z) (λ _ → b ≡ a)
  inject y b z a e with trans (sym (read y b)) (trans (cong decode e) (read z a))
  ... | refl = refl , same b a e
    where
    same : ∀ i j → code y i ≡ code y j → i ≡ j
    same false false _ = refl
    same true true _ = refl
    same false true p with free (wire (rep y)) p
    ... | ()
    same true false p with free (wire (rep y)) (sym p)
    ... | ()

-- A single raw Boolean output which carries an invariant signal
-- (in either polarity) cannot transform by complement.
one-port : ∀ {X : Set} (c : X → X) (f : X → Bool) (x : X) →
  f (c x) ≡ f x → f (c x) ≡ flip (f x) → Void
one-port c f x h e = apart (f x) (trans (sym h) e)

xor : Bool → Bool → Bool
xor false b = b
xor true b = flip b

stable-xor : ∀ a b → xor (flip a) (flip b) ≡ xor a b
stable-xor false false = refl
stable-xor false true = refl
stable-xor true false = refl
stable-xor true true = refl

undo : ∀ a b → xor a (xor a b) ≡ b
undo false b = refl
undo true false = refl
undo true true = refl

-- The physical coordinates (a,r) are retained. A reference r=false
-- reproduces xor, while flipping r as well restores equivariance.
target : Bool → Bool → Bool → Bool
target a b r = xor r (xor a b)

prepared : ∀ a b → target a b false ≡ xor a b
prepared a b = refl

reversible : ∀ a b r → target a (target a b r) r ≡ b
reversible false b r = undo r b
reversible true false false = refl
reversible true true false = refl
reversible true false true = refl
reversible true true true = refl

covariant : ∀ a b r → target (flip a) (flip b) (flip r) ≡ flip (target a b r)
covariant a b false rewrite stable-xor a b = refl
covariant a b true rewrite stable-xor a b with xor a b
... | false = refl
... | true = refl
