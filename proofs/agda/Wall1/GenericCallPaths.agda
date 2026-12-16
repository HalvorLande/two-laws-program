{-# OPTIONS --safe --without-K #-}

module Wall1.GenericCallPaths where

-- The single target telescope has P : Unit → Type, m : P(t(*)),
-- v : P(*), u : Unit in that order. We compare the resulting stock
-- syntax. This is not a derivation of a permission to publish a rule.
open import Agda.Builtin.Equality using (_≡_; refl)
open import LawV2.GenericSubstitutionNaturality
open import Wall1.ForkFactor as F using (Slot; P; m; family)
open import Wall1.ForkTree using (Tree; hole; point; fork; eval; pat; subst-eval; inert; faithful)
open import Wall1.GenericCall
open import Wall1.SpecializeDiamond
open import Wall1.SpecializeMaps using (apps)
open import Wall1.SpecializeInert as I using (inert-normal)
import Wall1.CompositionSyntax as C
import Wall1.ConsumerSyntax as K

private variable
  V : Set

Target = Lift (Lift Slot)

p₀ m₀ v u : Target
p₀ = free (free P)
m₀ = free (free m)
v = free bound
u = bound

A B : Tree → Sub Source Target
A t = entries (family p₀ t) (k-var m₀) (k-var u)
B t = entries (k-var p₀) (k-var v) (pat t)

apply-family : (p : V) (t : Tree) (x : KTm V) →
               k-app (family p t) x ≈ k-app (k-var p) (eval t x)
apply-family p t x = via (forward (step (beta (stay _) (stay x)) stop))
  (by-eq (cong (k-app (k-var p)) (subst-eval (C.one x) t (k-var bound))))

same-type : (t : Tree) → query (A t) ≈ query (B t)
same-type t = apply-family p₀ t (k-var u)

method-A : (t : Tree) → method (A t) ≈ k-app (k-var p₀) (eval t k-unit)
method-A t = apply-family p₀ t k-unit

method-B : (t : Tree) → method (B t) ≡ k-app (k-var p₀) k-unit
method-B t = refl

normal-A : (t : Tree) → Normal (observe (A t))
normal-A t = normal-call (F.clean p₀ t) (λ ()) (λ ())

normal-B : (t : Tree) → Normal (observe (B t))
normal-B t = normal-call (λ ()) (λ ()) (inert-normal (inert t))

-- Even the motive alone distinguishes the direct calls, regardless
-- of whether the two method positions have distinct names.
different-family : (t : Tree) → family p₀ t ≈ k-var p₀ → K.Empty
different-family t h with unique (F.clean p₀ t) (λ ()) h
... | ()

different-method : k-var m₀ ≈ k-var v → K.Empty
different-method h with unique (λ ()) (λ ()) h
... | ()

different : (s t : Tree) → observe (A s) ≈ observe (B t) → K.Empty
different s t h = different-family s (reflect (A s) (B t) h (free P))

private
  var-app : ∀ {x : KTm V} {p} → Normal x → Normal (k-app (k-var p) x)
  var-app n (K.ap₁ ())
  var-app n (K.ap₂ h) = n h

  arg : ∀ {p q a b : KTm V} → k-app p a ≡ k-app q b → a ≡ b
  arg refl = refl

  fixed : (t : Tree) → I.Inert (eval {V} t k-unit)
  fixed hole = I.pt
  fixed point = I.pt
  fixed (fork a b) = I.node (fixed a) (fixed b)

-- The two paths reach the same result type precisely at the same
-- tree. No assumption that the two calls are convertible is used.
same-tree : (s t : Tree) → query (A s) ≈ query (B t) → s ≡ t
same-tree s t h = faithful s t (arg (unique (var-app (inert-normal (inert s)))
  (var-app (inert-normal (inert t))) (via (back (same-type s)) h)))

same-argument : (t : Tree) → A t bound ≈ B t bound → t ≡ hole
same-argument t h = faithful t hole (unique (inert-normal (inert t)) (λ ()) (back h))

-- Both hole and point have t(*) = *. A nontrivial E node remains
-- visible even at the point, until a separate equation is supplied.
data Leaf : Tree → Set where
  open-leaf : Leaf hole
  closed-leaf : Leaf point

same-domain : (t : Tree) → method (A t) ≈ method (B t) → Leaf t
same-domain hole _ = open-leaf
same-domain point _ = closed-leaf
same-domain (fork a b) h with unique (var-app (inert-normal (fixed (fork a b))))
  (var-app (λ ())) (via (back (method-A (fork a b))) h)
... | ()

leaf-domain : ∀ {t} → Leaf t → method (A t) ≈ method (B t)
leaf-domain open-leaf = method-A hole
leaf-domain closed-leaf = method-A point

-- The smallest nontrivial instance t(u) = R(*,u).
small : Tree
small = fork point hole

fresh-method-needed : method (A small) ≈ method (B small) → K.Empty
fresh-method-needed h = abort (same-domain small h)
  where abort : Leaf small → K.Empty
        abort ()
