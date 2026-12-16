{-# OPTIONS --safe --without-K #-}

module Wall1.RepresentBoundary where

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.GenericSubstitutionNaturality
import Wall1.ConsumerSyntax as K
open import Wall1.ProjectStep
import Wall1.ProjectOld as O
open O using (Old)
import Wall1.ProjectGraph as Q
import Wall1.TransportJoin as J
open J using (_≈_)
import Wall1.TransportCongruence as G
open import Wall1.ReflectBackend using (_×_)
open import Wall1.RepresentSyntax

private variable
  V W Z : Set
  a b c d f g i j r s t u v w x y z A B : KTm V

import Wall1.RepresentSound as D
import Wall1.RepresentDomain as H
import Wall1.RepresentClosure as L
import Wall1.RepresentProbe as T
import Wall1.ProjectKlop as B
import Wall1.ProjectPaths as P
import Wall1.ProjectTrees as Trees
open import Wall1.CompositionSyntax using (here; up)

-- A stuck open call has a shape and is confluent. It cannot reach
-- any old term. Closing the index repairs the failure.
stuck : KTm (Lift V)
stuck = R here k-unit

no-return : H.Returns (stuck {V}) → K.Empty
no-return (_ , ((() , _) , _) , done)
no-return (_ , _ , more (ap₁ (ap₁ ())) _)
no-return (_ , _ , more (ap₁ (ap₂ ())) _)
no-return (_ , _ , more (ap₂ ()) _)

confluent : P.Peak (stuck {V})
confluent = Trees.peak (Trees.node (Trees.leaf tt) (Trees.leaf tt))

repair : Erase (subst (K.one {V} k-unit) stuck) k-unit
repair = project point point tt (Q.direct J.same J.same)

-- Raw success alone cannot imply confluence. The counterexample
-- reaches the old type U but has an incompatible second branch.
bad : KTm V
bad = B.F B.X

success : H.Returns (bad {V})
success = _ , tt , B.first

impossible : P.Peak (bad {V}) → K.Empty
impossible h with h B.first B.second
... | join _ p q = B.apart p q

-- The old-conversion closure genuinely enlarges the domain.
-- Arbitrary reductions in the discarded subterm are allowed.
discard : KTm V
discard = k-app (k-lam k-unit-ty k-unit) bad

strict-fails : Certified (discard {V}) → K.Empty
strict-fails (_ , app _ q) = impossible (D.peak q)

expanded : L.Represents (discard {V}) k-unit
expanded = L.via (J.forward (K.more K.beta K.done)) point

survives : Steps discard t → Steps t k-unit
survives p with L.peak expanded p (once beta)
... | join _ q done = q
... | join _ _ (more () _)

-- Positive probes do not make joinability transitive on the whole
-- raw syntax. The same bad middle term passes both comparisons.
left : H.Returns (T.test k-unit-ty B.e (bad {V}))
left = T.succeed tt (back (forward B.first))

right : H.Returns (T.test k-unit-ty (bad {V}) (B.F B.e))
right = T.succeed tt (forward B.second)

ends : H.Returns (T.test k-unit-ty B.e (B.F (B.e {V}))) → K.Empty
ends h with T.detect h
... | join _ l r = B.apart l r

-- Demanding the result only after applying the probe to a
-- constant loses the comparison. Both tags reduce to the point
-- regardless of the tested terms.
constant : KTm V → KTm V
constant A = k-lam A k-unit

lost : Steps (k-app (T.test A t u) (constant A)) k-unit
lost = more beta (more (ap₁ (ap₂ beta)) (more (ap₂ (ap₂ (ap₁ (ap₂ beta)))) (once read)))
