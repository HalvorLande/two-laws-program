{-# OPTIONS --safe --without-K #-}

module Wall1.BehaveTogether where

open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.GenericSubstitutionNaturality
open import Wall1.ReflectBackend using (_×_)
open import Wall1.ProjectStep
import Wall1.ProjectOld as O
import Wall1.ProjectPaths as P
open P using (Peak)
import Wall1.ConsumerSyntax as K
import Wall1.RepresentStrip as S
import Wall1.TransportJoin as J
import Wall1.BehavePoint as D
open D using (Must; Stable)
import Wall1.BehaveBoundary as B
open B using (Together; probe)
import Wall1.BehaveFrame as F
import Wall1.BehaveRelation as Rl

private variable
  V I : Set
  t u v x y a : KTm V

-- Independent reductions on the two sides may be chosen in either
-- order. In particular the common descendant from the first test
-- is a valid new choice on the right in the second test.
swap : Together t u → Together u t
swap h p q = back (h q p)

source : Together t u → Peak t
source h p q with h p done
... | join _ l r with h q r
... | join _ m n = join _ (append l n) m

parts : Together t u → Peak t × Peak u × Join t u
parts h = source h , source (swap h) , h done done

assemble : Peak t → Peak u → Join t u → Together t u
assemble h k j p q = P.sufficient k (P.sufficient h (back (forward p)) j) (forward q)

-- Transitivity needs no global confluence. The two comparisons
-- already contain confluence at the common middle term.
through : Together t u → Together u v → Together t v
through h k p q = P.sufficient (source k) (h p done) (k done q)

-- Even transitivity is unnecessary in the maximality hypothesis.
-- Every symmetric, reduct-closed subrelation of Join lies inside
-- Together. The two sides may reduce independently.
greatest : (E : KTm V → KTm V → Set) →
  (∀ {x y} → E x y → E y x) →
  (∀ {x y z} → Steps x y → E x z → E y z) →
  (∀ {x y} → E x y → Join x y) →
  ∀ {x y} → E x y → Together x y
greatest E rev move meet h p q = meet (rev (move q (rev (move p h))))

-- These two backward rules give the stronger closure required of
-- the behavioral relations, including expansion of pending calls.
convert : t J.≈ u → Together u v → Together t v
convert e h = assemble (S.peak e (source h)) (source (swap h))
  (S.left (J.back e) (h done done))

pending : F.Wait t u → Together u v → Together t v
pending e h p q = P.sufficient (source h) (F.cofinal e p) (h done q)

Common : Rl.Rel V
Rl.eq Common = Together
Rl.flip Common = swap
Rl.chain Common = through
Rl.reduct Common e h p q = h (append e p) q
Rl.old Common = convert
Rl.wait Common = pending

largest : (X : Rl.Rel V) → (∀ {x y} → Rl.eq X x y → Join x y) → X Rl.⊆ Common
largest X = greatest (Rl.eq X) (Rl.flip X) (Rl.reduct X)

-- A pending frame and its answer pass the stable fresh test
-- precisely when the answer is confluent at its own source.
frame : F.Wait t u → Peak u → Stable (probe t u)
frame e h = B.sufficient (pending e h)

frame-only : F.Wait t u → Stable (probe t u) → Peak u
frame-only _ h = source (swap (B.forced h))

-- Restriction to old syntax is exactly old conversion.
old-sound : O.Old t → O.Old u → Together t u → t J.≈ u
old-sound h k e = O.reflect h k (e done done)

old-complete : O.Old t → O.Old u → t J.≈ u → Together t u
old-complete h k e = assemble (P.original h) (P.original k) (O.extend e)

-- Both ground relations lie inside Common, even in mixed syntax.
answer : Must t a → Must u a → Together t u
answer h k p q = join _ (h p) (k q)

units : Rl.Unit {V} Rl.⊆ Common
units (h , k) = answer h k

names : Rl.Payload {V} Rl.⊆ Common
names (_ , h , k) = answer h k

-- At function type the distinction is strict. Behavioral equality
-- need not imply even one common reduct of the functions themselves.
module Separation (i : V) where
  f = D.delay (k-var i)
  g = D.constant (k-var i)

  equal : Rl.eq (Rl.Unit Rl.⇒ Rl.Payload) f g
  equal = Rl.delayed Rl.Payload (i , D.single , D.single)

  apart : Join f g → K.Empty
  apart = B.no-old (tt , tt)

  fails : Stable (probe f g) → K.Empty
  fails h = apart (B.forced h done done)

  calls : Stable x → Stable y → Stable (probe (k-app f x) (k-app g y))
  calls l r = B.sufficient (names (equal (l , r)))

open import LawV2.SelfContainmentGenerativity using (inr)
import Wall1.BehaveSpine as Sp
import Wall1.BehaveSpineBoundary as Sb

-- One generic test suffices to compare programs in the domain.
-- The tag remains fresh around the fully applied calls.
module Test (s : Sp.Shape) (f g : KTm I) where
  experiment = probe (Sp.sample s f) (Sp.sample s g)

  pass : Sp.Equal s f g → Stable experiment
  pass e with e (Sp.raise {s = s}) (Sp.raise {s = s}) (λ i → _ , D.single , D.single)
    (Sp.fresh s inr) (Sp.fresh s inr) (Sp.diagonal s (Sp.fresh s inr) (Sp.prepared s inr))
  ... | _ , l , r = B.sufficient (answer l r)

  complete : Sp.Unary s f → Sp.Unary s g → Stable experiment → Sp.Equal s f g
  complete h k p = Sp.generic s f g h k (B.forced p done done)

-- Existence of an answer on the generic sample separates cleanly
-- from confluence of all actual calls. Only the latter condition
-- quantifies over the assignments and supplied arguments.
module Admission {I : Set} (s : Sp.Shape) (f : KTm I) where
  Confluent : Set₁
  Confluent = ∀ {W : Set} (σ : Sub I W) → (∀ i → Sp.Hit (σ i)) →
              (xs : Sp.Args s W) → Sp.Ready s xs → Peak (Sp.call s (subst σ f) xs)

  existence : Sp.Unary s f → Sb.May (Sp.sample s f)
  existence h with Sp.observe {s = s} {f = f} h
  ... | i , p = i , p done

  confluence : Sp.Unary s f → Confluent
  confluence h σ q xs r = D.peak (snd (h σ q xs r))

  sufficient : Sb.May (Sp.sample s f) → Confluent → Sp.Unary s f
  sufficient h k σ q xs r with Sb.enough s f h σ q xs r
  ... | i , p = i , D.recover (λ ()) (k σ q xs r) p

-- Omitting either condition changes the domain. The previous raw
-- example supplies a generic answer for every shape. The literal
-- point at the empty shape always has confluent calls but no name.
module Independence (s : Sp.Shape) (V : Set) where
  module E = Sb.Example s V
  module A = Admission s E.bad

  succeeds : Sb.May (Sp.sample s E.bad)
  succeeds = Sb.witness s E.bad E.possible

  fails : A.Confluent → K.Empty
  fails k = E.rejected (A.sufficient succeeds k)

  module C = Admission Sp.nil (k-unit {V})

  confluent : C.Confluent
  confluent _ _ _ _ = D.peak D.point

  no-name : Sb.May (Sp.sample Sp.nil (k-unit {V})) → K.Empty
  no-name (_ , more () _)

import Wall1.BehaveSafety as Safety
import Wall1.ProjectSub as U

-- Arbitrary substitutions preserve an existing common reduct.
-- Exactly the safe substitutions preserve this entire relation,
-- including the separate confluence of the two original sources.
module Change {V W : Set} (σ : Sub V W) where
  Preserves : Set
  Preserves = ∀ {t u : KTm V} → Together t u → Together (subst σ t) (subst σ u)

  sufficient : Safety.Safe σ → Preserves
  sufficient h p with parts p
  ... | l , r , join _ a b = assemble (Safety.exact h 0 l) (Safety.exact h 0 r)
      (join _ (U.along σ a) (U.along σ b))

  necessary : Preserves → Safety.Safe σ
  necessary h = Safety.safe (λ p → h p)
