{-# OPTIONS --safe --without-K #-}

module Wall1.BehaveSafety where

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import LawV2.GenericSubstitutionNaturality
import Wall1.ConsumerSyntax as K
open K using (Empty)
open import Wall1.CompositionSyntax using (under)
open import Wall1.FunIndexBackend using (C)
open import Wall1.ProjectStep
open import Wall1.ProjectPaths using (Peak)
import Wall1.ProjectSub as U
import Wall1.ProjectLocal as L
import Wall1.ProjectOld as O
import Wall1.BehavePoint as F
open F using (Stable)
import Wall1.BehaveBoundary as B
import Wall1.BehaveFreeze as Z

private variable
  V W X : Set
  a b t u x y : KTm V
  σ : Sub V W
  τ : Sub W X

-- Preservation on all raw terms of the source context.
StableMap PeakMap : Sub V W → Set
StableMap {V} σ = ∀ {t : KTm V} → Stable t → Stable (subst σ t)
PeakMap   {V} σ = ∀ {t : KTm V} → Peak t → Peak (subst σ t)

-- One path to the normal point always survives. Confluence
-- ensures recoverability even from newly enabled reductions.
preserve : PeakMap σ → StableMap σ
preserve {σ = σ} h p = F.recover (λ ()) (h (F.peak p)) (U.along σ (p done))

-- First use the same fresh-function test as in BehaveBoundary.
probe-map : (σ : Sub V W) (t u : KTm V) →
  subst (lift-sub σ) (B.probe t u) ≡ B.probe (subst σ t) (subst σ u)
probe-map σ t u rewrite under σ t | under σ u = refl

fresh : StableMap (lift-sub σ) → PeakMap σ
fresh {σ = σ} h {t} p with h (B.diagonal p)
... | q rewrite probe-map σ t t = B.reflect-peak q

-- Even the extra binder can be dispensed with on raw syntax.
-- E with just its first argument has no head step. Its argument
-- is the only position where a reduction of the tag can occur.
tag : KTm V → KTm V
tag = k-app (k-global 0)

test : KTm V → KTm V → KTm V
test a b = R (tag a) (C k-unit-ty (tag b) k-unit k-unit)

private
  move : Steps a x → Steps b y → Steps (test a b) (test x y)
  move p q = append (inside (λ s → ap₁ (ap₂ (ap₂ s))) p)
                    (inside (λ s → ap₂ (ap₂ (ap₁ (ap₂ (ap₂ s))))) q)

  data Trace {V : Set} (a b : KTm V) : KTm V → Set where
    hit : Join a b → Trace a b k-unit
    open-test : ∀ {x y} → Steps a x → Steps b y → Trace a b (test x y)

  trace : Steps (test a b) t → Trace a b t
  trace done = open-test done done
  trace (more read done) = hit same
  trace (more read (more () _))
  trace (more (ap₁ (ap₁ ())) _)
  trace (more (ap₁ (ap₂ (ap₁ ()))) _)
  trace (more (ap₁ (ap₂ (ap₂ p))) ps) with trace ps
  ... | hit (join _ l r) = hit (join _ (more p l) r)
  ... | open-test l r = open-test (more p l) r
  trace (more (ap₂ (ap₁ (ap₁ (ap₁ ())))) _)
  trace (more (ap₂ (ap₁ (ap₁ (ap₂ (lam₁ ()))))) _)
  trace (more (ap₂ (ap₁ (ap₁ (ap₂ (lam₂ ()))))) _)
  trace (more (ap₂ (ap₁ (ap₂ ()))) _)
  trace (more (ap₂ (ap₂ (ap₂ ()))) _)
  trace (more (ap₂ (ap₂ (ap₁ (ap₂ (ap₁ ()))))) _)
  trace (more (ap₂ (ap₂ (ap₁ (ap₂ (ap₂ p))))) ps) with trace ps
  ... | hit (join _ l r) = hit (join _ l (more p r))
  ... | open-test l r = open-test l (more p r)
  trace (more (ap₂ (ap₂ (ap₁ (ap₁ (ap₂ (lam₁ ())))))) _)
  trace (more (ap₂ (ap₂ (ap₁ (ap₁ (ap₂ (lam₂ ())))))) _)
  trace (more (ap₂ (ap₂ (ap₁ (ap₁ (ap₁ (ap₁ ())))))) _)
  trace (more (ap₂ (ap₂ (ap₁ (ap₁ (ap₁ (ap₂ (lam₁ ()))))))) _)
  trace (more (ap₂ (ap₂ (ap₁ (ap₁ (ap₁ (ap₂ (lam₂ (pi₁ ())))))))) _)
  trace (more (ap₂ (ap₂ (ap₁ (ap₁ (ap₁ (ap₂ (lam₂ (pi₂ ())))))))) _)

accept : B.Together a b → Stable (test a b)
accept h p with trace p
... | hit _ = done
... | open-test l r with h l r
... | join _ p q = append (move p q) (once read)

detect : Stable (test a b) → B.Together a b
detect h p q with trace (h (move p q))
... | hit j = j

-- These two observations handle rejection as well as acceptance.
-- When the inputs never meet, every stage is still an open test.
reach : Join a b → Steps (test a b) k-unit
reach (join _ p q) = append (move p q) (once read)

reject : (Join a b → Empty) → Steps (test a b) k-unit → Empty
reject h p with trace p
... | hit j = h j

separate : Peak a → Peak b → (Join a b → Empty) → Peak (test a b)
separate h k n p q with trace p | trace q
... | hit j | _ with n j
...   | ()
separate h k n p q | open-test _ _ | hit j with n j
...   | ()
separate h k n p q | open-test l r | open-test m s with h l m | k r s
... | join _ i j | join _ v w = join _ (move i v) (move j w)

-- The fixed tag commutes with substitution definitionally.
necessary : StableMap σ → PeakMap σ
necessary h p = detect (h (accept p))

-- A source under one more binder is the body of a lambda at the
-- current level. Both reductions and joins pass through this wrapper.
private
  wrap : KTm (Lift V) → KTm V
  wrap = k-lam k-unit-ty

  body : ∀ {t : KTm (Lift V)} {a} → Steps (wrap t) a →
         Σ _ λ x → Σ (Steps t x) λ _ → wrap x ≡ a
  body done = _ , done , refl
  body (more (lam₁ ()) _)
  body (more (lam₂ p) ps) with body ps
  ... | _ , q , e = _ , more p q , e

  pack : ∀ {t : KTm (Lift V)} → Peak t → Peak (wrap t)
  pack h p q with body p | body q
  ... | _ , l , refl | _ , r , refl = respect lam₂ (h l r)

  unpack : ∀ {t : KTm (Lift V)} → Peak (wrap t) → Peak t
  unpack h p q with h (inside lam₂ p) (inside lam₂ q)
  ... | join _ l r with body l | body r
  ... | _ , m , refl | _ , n , refl = join _ m n

higher : PeakMap σ → PeakMap (lift-sub σ)
higher h p = unpack (h (pack p))

higher-stable : StableMap σ → StableMap (lift-sub σ)
higher-stable h = preserve (higher (necessary h))

-- In particular, requiring preservation below arbitrarily many
-- binders gives exactly the same class of substitutions.
Safe Confluent : Sub V W → Set
Safe σ = ∀ n → StableMap (liftN-sub n σ)
Confluent σ = ∀ n → PeakMap (liftN-sub n σ)

under-binders : PeakMap σ → Confluent σ
under-binders h zero = h
under-binders h (suc n) = under-binders (higher h) n

safe : PeakMap σ → Safe σ
safe h n = preserve (under-binders h n)

exact : Safe σ → Confluent σ
exact h = under-binders (fresh (h 1))

converse : Confluent σ → Safe σ
converse h = safe (h 0)

-- The largest class preserving all stable point results is itself
-- closed under identity, composition, and binder extension.
maximal : (P : Sub V W → Set) →
  (∀ {σ} → P σ → StableMap σ) → ∀ {σ} → P σ → Safe σ
maximal P h p = safe (necessary (h p))

identity : Safe (id-sub {V})
identity {V} = safe keep
  where
  keep : PeakMap (id-sub {V})
  keep {t} p rewrite subst-id t = p

compose : Safe τ → Safe σ → Safe (τ ∘s σ)
compose {τ = τ} {σ = σ} p q = safe (necessary keep)
  where
  keep : StableMap (τ ∘s σ)
  keep {t} h rewrite sym (subst-comp τ σ t) = p 0 (q 0 h)

extend : Safe σ → Safe (lift-sub σ)
extend h n = h (suc n)

-- Split renamings cannot introduce genuinely new reduction paths.
private
  pull : ∀ {w : KTm W} {r : V → W} → U.Split r → (t : KTm V) →
         Steps (rename r t) w → Σ _ λ x → Σ (Steps t x) λ _ → rename r x ≡ w
  pull h t done = t , done , refl
  pull {r = r} h t (more p ps) with U.pull r h t p refl
  ... | a , l , refl with pull h a ps
  ... | _ , m , e = _ , more l m , e

rename-peak : ∀ {r : V → W} → U.Split r → ∀ {t} → Peak t → Peak (rename r t)
rename-peak {r = r} h {t} k p q with pull h t p | pull h t q
... | _ , l , refl | _ , m , refl = respect (U.ren r) (k l m)

split : ∀ {r : V → W} → U.Split r → Safe (k-var ∘ r)
split {r = r} h = safe keep
  where
  keep : PeakMap (k-var ∘ r)
  keep {t} p rewrite sym (U.rename-as r t) = rename-peak h p

-- No image of such a map can even reach the Unit point. Freeze
-- the closed Klop peak at that name. A reduction of its image to
-- the point can be repeated at every occurrence of the marker.
private
  thaw : (σ : Sub V W) (i : V) → Steps (σ i) k-unit →
         Steps (subst σ (Z.freeze i B.raw)) B.raw
  thaw {W = W} σ i h = append
    (L.plug {σ = K.one (σ i)} {K.one k-unit}
      (λ { bound → h ; (free _) → done }) (Z.pack (B.raw {W})))
    (O.embed (Z.unpack B.raw))

no-point : ∀ {σ : Sub V W} → PeakMap σ → ∀ i → Steps (σ i) k-unit → Empty
no-point {σ = σ} h i p = B.fork (λ l r → k (append q l) (append q r))
  where
  q = thaw σ i p
  k = h (F.peak (F.inert (Z.frozen i B.raw)))

unsafe : StableMap (K.one (k-unit {V})) → Empty
unsafe h = no-point (necessary h) bound done

failure : Safe (Z.close {Empty}) → Empty
failure h = Z.failure (h 0 (Z.before B.raw))
