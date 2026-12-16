{-# OPTIONS --safe --without-K #-}

-- Raw controls for the arity and annotation hypotheses of ReflectSample.
-- The companion reflect.rs checks the dependent types of the selector
-- and the return against the native implementation.
module Wall1.ReflectSelector where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat)
open import LawV2.GenericSubstitutionNaturality
open import Wall1.SpecializeDiamond hiding (first; second)
open import Wall1.ReflectFixed using (Public; star; unit; name; motive; feed; Fixed; normal)
import Wall1.ConsumerSyntax as K

private variable
  V : Set
  α : V → Nat
  t u : KTm V

Outside : (V → Nat) → KTm V → Set
Outside α t = ∀ {u} → Public α 0 u → t ≈ u → K.Empty

private
  exclude : Normal t → (Public α 0 t → K.Empty) → Outside α t
  exclude n k p e with unique n (normal p) e
  ... | refl = k p

  lambda : ∀ {A : KTm V} {b} → Normal A → Normal b → Normal (k-lam A b)
  lambda h g (K.lam₁ p) = h p
  lambda h g (K.lam₂ p) = g p

  arrow : ∀ {A : KTm V} {b} → Normal A → Normal b → Normal (k-pi A b)
  arrow h g (K.pi₁ p) = h p
  arrow h g (K.pi₂ p) = g p

  use : ∀ {a b t : KTm V} → Normal a → Normal b → Normal t → Normal (K.use a b t)
  use h g r (K.ap₁ (K.ap₁ (K.ap₁ ())))
  use h g r (K.ap₁ (K.ap₁ (K.ap₂ p))) = h p
  use h g r (K.ap₁ (K.ap₂ p)) = g p
  use h g r (K.ap₂ p) = r p

  unary : ∀ {i} {a : KTm V} → Normal a → Normal (k-app (k-var i) a)
  unary h (K.ap₁ ())
  unary h (K.ap₂ p) = h p

  binary : ∀ {i} {a b : KTm V} → Normal a → Normal b →
           Normal (k-app (k-app (k-var i) a) b)
  binary h g (K.ap₁ p) = unary h p
  binary h g (K.ap₂ p) = g p

-- In the order P, v, w, S, z, b, the two constants v,w have type
-- P(*), S has two P(*) parameters, z:U and b:P(z).
data Slot : Set where
  P v w S z b : Slot

ar : Slot → Nat
ar P = 1
ar S = 2
ar _ = 0

A : KTm (Lift Slot)
A = k-pi (k-app (k-var (free P)) (k-var bound))
         (k-app (k-var (free (free P))) k-unit)

identity : KTm Slot
identity = k-lam (k-app (k-var P) k-unit) (k-var bound)

-- h(x)b remains an oversaturated E even when x is the point.
hidden : KTm Slot → KTm Slot
hidden x = k-app (K.use (k-lam k-unit-ty A) identity x) (k-var b)

hidden-normal : ∀ {x} → Normal x → Normal (hidden x)
hidden-normal n (K.ap₁ q) = use
  (lambda (λ ()) (arrow (unary (λ ())) (unary (λ ()))))
  (lambda (unary (λ ())) (λ ())) n q
hidden-normal n (K.ap₂ ())

hidden-out : ∀ {x} → Normal x → Outside ar (hidden x)
hidden-out n = exclude (hidden-normal n) (λ { (feed (feed (feed (feed () _) _) _) _) })

generic-out : Outside ar (hidden (k-var z))
generic-out = hidden-out (λ ())

point-out : Outside ar (hidden k-unit)
point-out = hidden-out (λ ())

-- Apply the same binary selector twice. Neither deleting the hidden
-- computation nor identifying the two open terms is a stock step.
choose : KTm Slot → KTm Slot → KTm Slot
choose a c = k-app (k-app (k-var S) a) c

short long : KTm Slot
short = choose (k-var v) (k-var w)
long = choose (k-var v) (choose (hidden (k-var z)) (k-var w))

visible : Public ar 0 short
visible = feed (feed (name S) (name v)) (name w)

invisible : Outside ar long
invisible = exclude (binary (λ ()) (binary (hidden-normal (λ ())) (λ ()))) bad
  where
  bad : Public ar 0 long → K.Empty
  bad (feed (feed _ _) (feed (feed _ h) _)) = generic-out h same

different : long ≈ short → K.Empty
different = invisible visible

-- Preserve P,v,w,z,b and replace S by either structural projection.
-- These assignments change the prefix. A lambda is not a Fixed image.
data Projection : Set where first second : Projection

projection : Projection → KTm Slot
projection d = k-lam (k-app (k-var P) k-unit)
               (k-lam (k-app (k-var (free P)) k-unit) (k-var (pick d)))
  where
  pick : Projection → Lift (Lift Slot)
  pick first = free bound
  pick second = bound

special : Projection → Sub Slot Slot
special d S = projection d
special d i = k-var i

not-fixed : ∀ d → Fixed ar ar (special d) → K.Empty
not-fixed d h with h S
... | ()

answer : Projection → KTm Slot
answer first = k-var v
answer second = k-var w

public-answer : ∀ d → Public ar 0 (answer d)
public-answer first = name v
public-answer second = name w

private
  left : ∀ i t → k-app (k-app (projection first) (k-var i)) t ↠ k-var i
  left i t = step (app (beta (stay _) var) (stay t)) (step (beta var (stay t)) stop)

  right : ∀ t u → k-app (k-app (projection second) t) u ↠ u
  right t u = step (app (beta (stay _) (stay t)) (stay u)) (step (beta var (stay u)) stop)

short-image : ∀ d → subst (special d) short ↠ answer d
short-image first = left v _
short-image second = right _ _

long-image : ∀ d → subst (special d) long ↠ answer d
long-image first = left v _
long-image second = then* (right _ _) (right _ _)

agree : ∀ d → subst (special d) long ≈ subst (special d) short
agree d = meet (answer d) (long-image d) (short-image d)

-- Even at fixed arity a sample establishes existence, not uniqueness
-- across different original bodies. Two first-order programs returning
-- Unit coincide on the point and are distinct at their generic input.
module Collision where
  zeroes : ⊤ → Nat
  zeroes _ = 0

  sample : Sub ⊤ ⊤
  sample _ = k-unit

  fixed : Fixed zeroes zeroes sample
  fixed _ = star

  original : k-var tt ≈ k-unit → K.Empty
  original e with unique (λ ()) (λ ()) e
  ... | ()

  equal : subst sample (k-var tt) ≡ subst sample k-unit
  equal = refl

  -- A slot whose image is the type U can repair a malformed annotation.
  -- This example concerns untyped shape alone: a lambda with variable
  -- domain would already fail the generic E-motive type check.
  repair : Sub ⊤ ⊤
  repair _ = k-unit-ty

  repairs : Fixed zeroes zeroes repair
  repairs _ = unit

  malformed : KTm ⊤
  malformed = K.use (k-lam (k-var tt) k-unit-ty) k-unit k-unit

  broken : Outside zeroes malformed
  broken = exclude (use (lambda (λ ()) (λ ())) (λ ()) (λ ()))
    (λ { (feed (feed (feed () _) _) _) })

  repaired : Public zeroes 0 (subst repair malformed)
  repaired = feed (feed (motive unit) star) star
