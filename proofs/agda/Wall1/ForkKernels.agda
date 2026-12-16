{-# OPTIONS --safe --without-K #-}

module Wall1.ForkKernels where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.GenericSubstitutionNaturality
open import Wall1.SpecializeDiamond
open import Wall1.ForkTree
open import Wall1.ForkFactor
open import Wall1.ForkSyntax using (Live; root; left; right; Kernel; transfer)
open import Wall1.SpecializeInspect using (Decision; yes; no)
open import Wall1.ConsumerSyntax using (Empty)

private variable
  s t a : Tree

-- All stock comparisons on the two slots, including arbitrary raw
-- terms under binders, are controlled by one comparison.
Implies : Tree → Tree → Set
Implies t s = ∀ x y → Kernel t x y → Kernel s x y

Test : Tree → Set
Test t = Kernel t (family P point) (k-var P)

post : Factor t s → Implies t s
post {t} {s} (σ , e) x y h =
  via (back (carry t s σ e x)) (via (move σ h) (carry t s σ e y))

-- A tree built from the point alone can be issued from every tree.
closed : Builds point s → Builds a s
closed copy = const
closed const = const
closed (node h k) = node (closed h) (closed k)

freeze : (t : Tree) → Test t → Builds point t
freeze t = necessary (assign t) P P point t

collapse : (t : Tree) → Builds point t → Test t
collapse t h = via (by-eq (change (assign t) P point))
  (via (substitute point t P) (by-eq (cong (family P) (pinned h))))
  where
  pinned : ∀ {s} → Builds point s → s [ point ] ≡ s
  pinned copy = refl
  pinned const = refl
  pinned (node p q) = cong₂ fork (pinned p) (pinned q)

data Case (t : Tree) : Set where
  open-path : Live t → Case t
  ground : Builds point t → Case t

classify : (t : Tree) → Case t
classify hole = open-path root
classify point = ground const
classify (fork a b) with classify a | classify b
... | open-path p | _ = open-path (left p)
... | ground _ | open-path p = open-path (right p)
... | ground p | ground q = ground (node p q)

only : Implies t s → Test t → Test s
only h = h (family P point) (k-var P)

enough : (t s : Tree) → (Test t → Test s) → Implies t s
enough t s h with classify t
... | open-path p = transfer p s
... | ground f = post (construct (closed (freeze s (h (collapse t f)))))

private
  absurd : {A : Set} → Empty → A
  absurd ()

kernel? : (t s : Tree) → Decision (Implies t s)
kernel? t s with build? point t | build? point s
... | _ | yes q = yes (post (construct (closed q)))
... | no f | no _ = yes (enough t s (λ h → absurd (f (freeze t h))))
... | yes p | no f = no (λ h → f (freeze s (only h (collapse t p))))

-- The two classes are strictly different. A live path can never
-- be built unless the generating tree has a live path.
propagate : Builds t s → Live s → Live t
propagate copy d = d
propagate (node h _) (left d) = propagate h d
propagate (node _ k) (right d) = propagate k d

separates : Live t → Test t → Empty
separates {t} d h with propagate (freeze t h) d
... | ()

-- Combine the three tests on one and the same family of examples.
open import Agda.Builtin.Nat using (Nat)
open import Wall1.ForkView using (Word; wrapped; []; _∷_)
open import Wall1.ForkAntichain using (spine; antichain)
open import Wall1.ForkExtension using (OneSquare; obstruction)

private variable n : Nat

path : ∀ (x : Word wrapped n) → Live (spine x)
path [] = root
path (d ∷ x) = right (path x)

all-comparisons : (x y : Word wrapped n) → Implies (spine x) (spine y)
all-comparisons x y = transfer (path x) (spine y)

only-identical : (x y : Word wrapped n) → ∀ {f} → OneSquare (spine x) (spine y) f → x ≡ y
only-identical x y h = antichain x y (obstruction h)
