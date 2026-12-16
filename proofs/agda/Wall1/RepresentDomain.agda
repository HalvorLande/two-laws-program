{-# OPTIONS --safe --without-K #-}

module Wall1.RepresentDomain where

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
open import Wall1.RepresentStep using (literal; follow)
import Wall1.ProjectPaths as P

-- An operational condition, phrased exclusively in terms of
-- original mixed syntax and actual forward steps.
Returns : KTm V → Set
Returns t = Σ _ (λ a → Old a × Steps t a)

returns : Erase t a → Returns t
returns p with D.reduce p
... | _ , h , s , _ = _ , h , s

-- If both children have representatives, follow the first root step
-- of ANY successful execution. Steps inside either child preserve
-- its old class. No diagram for the parent is assumed in advance.
witness : Erase r i → Erase u a → Steps (R r u) t → Old t →
          Σ _ λ b → Old b × Q.Result i a b
witness p q done ((() , _) , _)
witness point q (more reset _) _ = _ , old q , Q.direct J.same J.same
witness p q (more read _) _ with literal p q
... | _ , h , e = _ , old h , e
witness p q (more (ap₁ (ap₁ ())) _) _
witness p q (more (ap₁ (ap₂ s)) ps) h with follow p s
... | _ , k , e with witness k q ps h
... | _ , l , g = _ , l , Q.transport (J.back e) J.same J.same g
witness p q (more (ap₂ s) ps) h with follow q s
... | _ , k , e with witness p k ps h
... | _ , l , g = _ , l , Q.transport J.same (J.back e) J.same g

call : Certified r → Certified u → Returns (R r u) → Certified (R r u)
call (_ , p) (_ , q) (_ , h , ps) with witness p q ps h
... | _ , o , e = _ , project p q o e

-- R is binary in the grammar. Its bare head and one-argument
-- application are not nodes. The condition on each complete call
-- is checked as an open expression in its own binder context.
data AllCalls {V : Set} : KTm V → Set where
  var : ∀ {i} → AllCalls (k-var i)
  sort : ∀ {n} → AllCalls (k-sort n)
  point : AllCalls k-unit
  unit : AllCalls k-unit-ty
  global : ∀ {n} → Old {V} (k-global n) → AllCalls (k-global n)
  pi : ∀ {a b} → AllCalls a → AllCalls b → AllCalls (k-pi a b)
  sig : ∀ {a b} → AllCalls a → AllCalls b → AllCalls (k-sigma a b)
  lam : ∀ {a b} → AllCalls a → AllCalls b → AllCalls (k-lam a b)
  app : ∀ {a b} → AllCalls a → AllCalls b → AllCalls (k-app a b)
  pair : ∀ {a b c} → AllCalls a → AllCalls b → AllCalls c → AllCalls (k-pair a b c)
  first : ∀ {a} → AllCalls a → AllCalls (k-fst a)
  second : ∀ {a} → AllCalls a → AllCalls (k-snd a)
  project : ∀ {r u} → AllCalls r → AllCalls u → Returns (R r u) → AllCalls (R r u)

necessary : Erase t a → AllCalls t
necessary var = var
necessary sort = sort
necessary unit = unit
necessary point = point
necessary (global h) = global h
necessary (pi p q) = pi (necessary p) (necessary q)
necessary (sig p q) = sig (necessary p) (necessary q)
necessary (lam p q) = lam (necessary p) (necessary q)
necessary (app p q) = app (necessary p) (necessary q)
necessary (pair p q k) = pair (necessary p) (necessary q) (necessary k)
necessary (first p) = first (necessary p)
necessary (second p) = second (necessary p)
necessary h@(project p q _ _) = project (necessary p) (necessary q) (returns h)

sufficient : AllCalls t → Certified t
sufficient var = _ , var
sufficient sort = _ , sort
sufficient unit = _ , unit
sufficient point = _ , point
sufficient (global h) = _ , global h
sufficient (pi p q) = _ , pi (snd (sufficient p)) (snd (sufficient q))
sufficient (sig p q) = _ , sig (snd (sufficient p)) (snd (sufficient q))
sufficient (lam p q) = _ , lam (snd (sufficient p)) (snd (sufficient q))
sufficient (app p q) = _ , app (snd (sufficient p)) (snd (sufficient q))
sufficient (pair p q k) = _ , pair (snd (sufficient p)) (snd (sufficient q)) (snd (sufficient k))
sufficient (first p) = _ , first (snd (sufficient p))
sufficient (second p) = _ , second (snd (sufficient p))
sufficient (project p q w) = call (sufficient p) (sufficient q) w

confluent : AllCalls t → P.Peak t
confluent h = D.peak (snd (sufficient h))
