{-# OPTIONS --safe --without-K #-}

module Wall1.TransportCost where

-- A charge is one application of a single constructor equation to
-- one predicate. That predicate may erase or repeat its input and
-- contain arbitrary redexes. Ordinary stock conversion is free.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import LawV2.GenericSubstitutionNaturality
open import Wall1.SpecializeDiamond using (_≈_; same; via; by-eq; back; forward; Normal; unique; move)
open import Wall1.SpecializeMaps using (apps; fill)
open import Wall1.TransportReceipt
import Wall1.ConsumerSyntax as K
import Wall1.CompositionSyntax as C
import Wall1.ForkLift as L
import Wall1.GenericCall as G

private variable
  V W : Set
  a b c d x y z m : KTm V
  n : Nat

data Trace {V : Set} : Nat → KTm V → KTm V → Set where
  finish : ∀ {x y} → x ≈ y → Trace zero x y
  issue : ∀ {n x y} (p m : KTm V) (q : KTm (Lift V)) →
          x ≈ C.cut (K.use p m k-unit) q → Trace n (C.cut m q) y → Trace (suc n) x y

start : x ≈ y → Trace n y z → Trace n x z
start h (finish e) = finish (via h e)
start h (issue p b q e r) = issue p b q (via h e) r

end : Trace n x y → y ≈ z → Trace n x z
end (finish h) e = finish (via h e)
end (issue p b q h r) e = issue p b q h (end r e)

change : (σ : Sub V W) {x y : KTm V} → Trace n x y → Trace n (subst σ x) (subst σ y)
change σ (finish e) = finish (move σ e)
change σ (issue p b q e r) = issue (subst σ p) (subst σ b) (subst (lift-sub σ) q)
  (via (move σ e) (by-eq (C.cut-subst σ (K.use p b k-unit) q)))
  (start (by-eq (sym (C.cut-subst σ b q))) (change σ r))

private
  into : KTm (Lift V) → Sub (Lift V) (Lift V)
  into q bound = q
  into q (free i) = k-var (free i)

  fusion : (q w : KTm (Lift V)) (a : KTm V) →
           C.cut a (subst (into q) w) ≡ C.cut (C.cut a q) w
  fusion q w a = trans (subst-comp (C.one a) (into q) w)
    (subst-cong (λ { bound → refl ; (free _) → refl }) w)

context : (w : KTm (Lift V)) {x y : KTm V} → Trace n x y → Trace n (C.cut x w) (C.cut y w)
context w (finish e) = finish (fill e w)
context w (issue p b q e r) = issue p b (subst (into q) w)
  (via (fill e w) (by-eq (sym (fusion q w (K.use p b k-unit)))))
  (start (by-eq (fusion q w b)) (context w r))

-- Inputs on which an exact lower bound is read from the term.
data Tip {V : Set} : KTm V → Set where
  variable′ : ∀ {v} → Tip (k-var v)
  point′ : Tip k-unit

data Motive {V : Set} : KTm V → Set where
  family : ∀ {p} → Motive (k-var p)
  constant : Motive (k-lam k-unit-ty k-unit-ty)

data Shape {V : Set} : KTm V → Set where
  tip : ∀ {z} → Tip z → Shape z
  node : ∀ {p a b} → Motive p → Shape a → Shape b → Shape (K.use p a b)

-- A certificate of height at most n with the specified final tip.
-- A scrutinee has to return the point. A method returns the final tip.
data Bound {V : Set} : Nat → KTm V → KTm V → Set where
  leaf : ∀ {n z} → Tip z → Bound n z z
  branch : ∀ {n p a b z} → Bound n a z → Bound n b k-unit → Bound (suc n) (K.use p a b) z

weaken : Bound n x z → Bound (suc n) x z
weaken (leaf h) = leaf h
weaken (branch i j) = branch (weaken i) (weaken j)

clean : Shape x → Normal x
clean (tip point′) ()
clean (tip variable′) ()
clean (node f i j) = G.normal-call (ready f) (clean i) (clean j)
  where
  ready : ∀ {p : KTm _} → Motive p → Normal p
  ready family ()
  ready constant (K.lam₁ ())
  ready constant (K.lam₂ ())

private
  unchanged : Motive x → Mark m x y → x ≡ y
  unchanged family var = refl
  unchanged constant (lam unitTy unitTy) = refl

  record Residual (x y : KTm V) : Set where
    constructor residual
    field
      next : KTm V
      equal : y ≈ next
      shape : Shape next
      cost : ∀ {n z} → Bound n next z → Bound (suc n) x z

  read : Shape x → Mark m x y → Residual x y
  read (tip variable′) var = residual _ same (tip variable′) weaken
  read (tip point′) star = residual _ same (tip point′) weaken
  read (node f i j) (fire e h) = residual _ (via h (back e)) i (λ k → branch k (leaf point′))
  read (node f i j) (app (app (app glob h) l) r)
    with read i l | read j r | unchanged f h
  ... | residual x p sx a | residual y q sy b | refl =
    residual _ (apps (apps same p) q) (node f sx sy)
      (λ { (branch u v) → branch (a u) (b v) })

-- The raw intermediate terms need not be normalizable in advance.
-- Reflect the next charged move to a concrete normal representative.
lower : Shape x → Tip z → Trace n x z → Bound n x z
lower sx sz (finish e) with unique (clean sx) (clean (tip sz)) e
... | refl = leaf sz
lower sx sz (issue p b q h r)
  with follow (L.to-normal (clean sx) (back h)) (receipt p b q)
... | y , e , k with read sx k
... | residual w f sw bound′ = bound′ (lower sw sz (start (back (via (forward e) f)) r))
