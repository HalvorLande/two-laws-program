{-# OPTIONS --safe --without-K #-}

module Wall1.RepresentProbe where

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
import Wall1.RepresentSub as S
import Wall1.ProjectSub as U
open import Wall1.CompositionSyntax using (up; here)
open import Wall1.FunIndexBackend using (C)

-- A single mixed test for a common reduct. The function is bound,
-- so the tag stays neutral even after every outside substitution.
tag : KTm (Lift V) → KTm (Lift V)
tag = k-app here

check : KTm (Lift V) → KTm (Lift V) → KTm (Lift V)
check t u = R (tag t) (C k-unit-ty (tag u) k-unit k-unit)

domain : KTm V → KTm V
domain A = k-pi A k-unit-ty

test : KTm V → KTm V → KTm V → KTm V
test A t u = k-lam (domain A) (check (up t) (up u))

yes : KTm V → KTm V
yes A = k-lam (domain A) k-unit

private
  -- The ONLY steps before the outer read are in the two holes.
  -- Function-valued computation and reset would both need a point.
  invert : ∀ {x y w : KTm (Lift V)} → Steps (check x y) w → Old w → Join x y
  invert done ((() , _) , _)
  invert (more read _) h = same
  invert (more (ap₁ (ap₁ ())) _) h
  invert (more (ap₁ (ap₂ (ap₁ ()))) _) h
  invert (more (ap₁ (ap₂ (ap₂ p))) ps) h with invert ps h
  ... | join _ l r = join _ (more p l) r
  invert (more (ap₂ (ap₁ (ap₁ (ap₁ ())))) _) h
  invert (more (ap₂ (ap₁ (ap₁ (ap₂ (lam₁ ()))))) _) h
  invert (more (ap₂ (ap₁ (ap₁ (ap₂ (lam₂ ()))))) _) h
  invert (more (ap₂ (ap₁ (ap₂ ()))) _) h
  invert (more (ap₂ (ap₂ (ap₂ ()))) _) h
  invert (more (ap₂ (ap₂ (ap₁ (ap₂ (ap₁ ()))))) _) h
  invert (more (ap₂ (ap₂ (ap₁ (ap₂ (ap₂ p))))) ps) h with invert ps h
  ... | join _ l r = join _ l (more p r)
  invert (more (ap₂ (ap₂ (ap₁ (ap₁ (ap₂ (lam₁ ())))))) _) h
  invert (more (ap₂ (ap₂ (ap₁ (ap₁ (ap₂ (lam₂ ())))))) _) h
  invert (more (ap₂ (ap₂ (ap₁ (ap₁ (ap₁ (ap₁ ())))))) _) h
  invert (more (ap₂ (ap₂ (ap₁ (ap₁ (ap₁ (ap₂ (lam₁ ()))))))) _) h
  invert (more (ap₂ (ap₂ (ap₁ (ap₁ (ap₁ (ap₂ (lam₂ (pi₁ ())))))))) _) h
  invert (more (ap₂ (ap₂ (ap₁ (ap₁ (ap₁ (ap₂ (lam₂ (pi₂ ())))))))) _) h

  expose : ∀ {a w : KTm V} {b : KTm (Lift V)} →
           Steps (k-lam a b) w → Old w → H.Returns b
  expose done (_ , h) = _ , h , done
  expose (more (lam₁ p) ps) h = expose ps h
  expose (more (lam₂ p) ps) h with expose ps h
  ... | _ , k , qs = _ , k , more p qs

  lower : Join (up t) (up u) → Join t u
  lower {t = t} {u} (join _ l r) with U.along (K.one k-unit) l | U.along (K.one k-unit) r
  ... | p | q rewrite K.unpack t k-unit | K.unpack u k-unit = join _ p q

-- These implications do not assume certificates, termination,
-- old endpoints, or confluence of either tested expression.
accept : Join t u → Steps (test A t u) (yes A)
accept (join _ p q) = inside lam₂
  (append (inside (λ s → ap₁ (ap₂ (ap₂ s))) (inside (U.ren free) p))
  (append (inside (λ s → ap₂ (ap₂ (ap₁ (ap₂ (ap₂ s))))) (inside (U.ren free) q))
    (once read)))

detect : H.Returns (test A t u) → Join t u
detect (_ , h , p) with expose p h
... | _ , k , q = lower (invert q k)

succeed : Old A → Join t u → H.Returns (test A t u)
succeed h e = _ , ((h , tt) , tt) , accept e

-- The erasure domain of this same test is exactly the restriction
-- of the common-reduct test to certified subterms and annotation.
private
  forget : Certified (up t) → Certified t
  forget {t = t} (_ , h) with S.plug (S.single point) h
  ... | q rewrite K.unpack t k-unit = _ , q

  bodies : ∀ {x y : KTm (Lift V)} → Certified (check x y) → Certified x × Certified y
  bodies (_ , app (app (global ()) _) _)
  bodies (_ , project (app _ p) (app _ (app (app _ (app _ q)) _)) _ _) =
    (_ , p) , (_ , q)

reflects : Certified (test A t u) → Certified A × Certified t × Certified u × Join t u
reflects (_ , h@(lam (pi p _) q)) with bodies (_ , q)
... | l , r = (_ , p) , forget l , forget r , detect (H.returns h)

certify : Erase A B → Erase t a → Erase u b → Join t u → Erase (test A t u) (yes B)
certify k p q e = lam (pi k unit)
  (project (app var (S.raising free p))
    (S.code unit (app var (S.raising free q)) point point) tt
    (Q.coded (G.apps J.same
      (G.apps (G.apps J.same (G.apps J.same (G.ren free (J.back (D.reflect p q e))))) J.same))))

-- The test remains the same test under reindexing, even if
-- the reindexing identifies names or specializes the index.
open import Wall1.CompositionSyntax using (under)

natural : (σ : Sub V W) (A t u : KTm V) →
          subst σ (test A t u) ≡ test (subst σ A) (subst σ t) (subst σ u)
natural σ A t u rewrite under σ t | under σ u = refl
