{-# OPTIONS --safe --without-K #-}

module Wall1.TransportGraph where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import LawV2.GenericSubstitutionNaturality
open import Wall1.SpecializeDiamond using (_≈_; via; forward; step; stop; stay; beta; app; by-eq; back; same)
open import Wall1.ForkTree using (Tree; hole; point; fork; eval; subst-eval; _[_]; compose)
open import Wall1.TransportCost
open import Wall1.TransportTree hiding (minimum)
import Wall1.ConsumerSyntax as K
import Wall1.CompositionSyntax as C

-- A predicate D in two arguments. Index and section occur in the
-- same goal. No existential pairing operation is needed by a client.
data Name : Set where P v u m D : Name

X = KTm Name
p w x : X
p = k-var P
w = k-var v
x = k-var u

B : X → X
B = K.use p w

report : X → X → X
report a z = k-app (k-app (k-var D) a) z

graph : X → X
graph a = report a (B a)

target : X
target = report k-unit w

private
  -- Specialize the predicate to the second projection, solely in
  -- the lower-bound argument on raw expressions.
  project : Sub Name Name
  project D = k-lam k-unit-ty (k-lam k-unit-ty (k-var bound))
  project i = k-var i

  second : ∀ a z → subst project (report a z) ≈ subst project z
  second a z = forward (step (app (beta (stay _) (stay _)) (stay _))
                        (step (beta (stay _) (stay _)) stop))

  last : Trace 1 (report k-unit (K.use p w k-unit)) target
  last = issue p w (k-app (k-app (k-var (free D)) k-unit) (k-var bound)) same (finish same)

  follow-section : KTm (Lift Name)
  follow-section = k-app (k-app (k-var (free D)) C.here)
                        (K.use (k-var (free P)) (k-var (free v)) C.here)

  add : ∀ {i} {a b c : X} → Trace i a b → Trace 1 b c → Trace (suc i) a c
  add (finish h) k = start h k
  add (issue f b q h r) k = issue f b q h (add r k)

-- Every inner round uses the same equation r → *. The last uses
-- the constructor equation at P,v. The evidence is never branched.
upper : ∀ {n} (t : Tree) → Fits n t → Trace (suc n) (graph (eval t x)) target
upper {n} t h = add (context follow-section (collapse n t h x)) last

necessary : ∀ {n} (t : Tree) → Trace n (graph (eval t x)) target →
            Bound n (B (eval t x)) w
necessary t h = lower (node family (tip variable′) (tree t variable′)) variable′
  (start (back (via (second (eval t x) (B (eval t x)))
    (by-eq (cong B (subst-eval project t x)))))
    (end (change project h) (second k-unit w)))

positive : (t : Tree) → Trace zero (graph (eval t x)) target → K.Empty
positive t h with necessary t h
... | ()

minimum : ∀ {n} (t : Tree) → Trace (suc n) (graph (eval t x)) target → Fits n t
minimum t h with necessary t h
... | branch _ k = read t k

closed : (t : Tree) → Trace (suc (height t)) (graph (eval t k-unit)) target
closed t = start (by-eq (cong graph (compose t point x))) (upper (t [ point ]) (close t))

-- An independent variable survives every possible chain of these
-- constructor transports. This says nothing against supplying a new
-- comparison explicitly linking m with the section value.
independent : ∀ {n} (a : X) → Trace n (report a (k-var m)) target → K.Empty
independent a h with lower (tip variable′) variable′
  (start (back (second a (k-var m))) (end (change project h) (second k-unit w)))
... | ()

nested : Trace 2 (graph (eval (fork point point) x)) target
nested = closed (fork point point)

short : Trace 1 (graph (eval (fork point point) x)) target → K.Empty
short h with minimum (fork point point) h
... | fits _ ()
