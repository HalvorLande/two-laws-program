{-# OPTIONS --safe --without-K #-}

module Wall1.FunIndexTrees where

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import LawV2.GenericSubstitutionNaturality
open import Wall1.ReflectFixed using (extend)
open import Wall1.CompositionSyntax using (here; up)
import Wall1.ConsumerSyntax as K
open K using (Step; Steps; use; Empty; Theory; stock; plus-compute)

open import Wall1.FunIndexPanel
open import Wall1.FunIndexReflection using (code; public-code)
open import Wall1.FunIndexPublic
open import Wall1.FunIndexGuard using (Avoids; follow)
open import Wall1.FunIndexBackend using (C; C-map; C-point; constant-use)
open import Wall1.ReflectSelector using (Slot; P; v; w; S; z; ar; choose)
open import Wall1.CoverErase using (base; selector; L; ref; select; apply; compute)
open import Wall1.CoverBody using (slots)
open import Wall1.ReflectReduction using (Strict)
open import Wall1.ConsumerReplay using (Normal; stays)
import Wall1.ReflectReduction as D
import Wall1.SpecializeDiamond as B
import Wall1.TransportJoin as J
import Wall1.TransportCongruence as G
import Wall1.CompositionSyntax as O
open import Wall1.ForkTree using (Tree; eval; Builds; hole; fork) renaming (point to leaf)
open import Wall1.ForkSyntax using (Live)
open import Wall1.ForkKernels using (classify; open-path; ground)
open import Wall1.FunIndexBackendTrees using (erases; requires)
import Wall1.FunIndexBackendTrees as T
open import LawV2.SelfContainmentGenerativity using (_⊎_; inl; inr)

private variable
  i : Theory
  a r : Tm
  α : Slot → Nat

-- A stock-checked obstruction outside the five grants. The old
-- hidden function is public now. Use a pair under a stuck use.
product : Tm
product = k-sigma base (up base)

seed : Tm
seed = k-pair product (k-var v) (k-var w)

H : Tm
H = k-fst (use (k-lam k-unit-ty (up product)) seed (k-var z))

witness = choose (k-var v) H

H-ok : Strict L H base
H-ok = D.first (constant-use (D.sig formed (D.wk formed) B.same)
  (D.pair (D.sig formed (D.wk formed) B.same) B.same (ref v) (ref w) B.same) (ref z)) B.same

checked : Strict L witness base
checked = select (ref v) H-ok

private
  atom : ∀ {V} {p : V} → Normal i (k-app (k-var p) k-unit)
  atom (K.ap₁ ())
  atom (K.ap₂ ())

  small : ∀ {V} {p : V} → Normal i (k-sigma (k-app (k-var p) k-unit)
                                         (k-app (k-var (free p)) k-unit))
  small (K.sum₁ r) = atom r
  small (K.sum₂ r) = atom r

  solid : Normal i H
  solid (K.pr₁ (K.ap₁ (K.ap₁ (K.ap₁ ()))))
  solid (K.pr₁ (K.ap₁ (K.ap₁ (K.ap₂ (K.lam₁ ())))))
  solid (K.pr₁ (K.ap₁ (K.ap₁ (K.ap₂ (K.lam₂ s))))) = small s
  solid (K.pr₁ (K.ap₁ (K.ap₂ (K.pair₀ s)))) = small s
  solid (K.pr₁ (K.ap₁ (K.ap₂ (K.pair₁ ()))))
  solid (K.pr₁ (K.ap₁ (K.ap₂ (K.pair₂ ()))))
  solid (K.pr₁ (K.ap₂ ()))

  still : Normal i witness
  still (K.ap₁ (K.ap₁ ()))
  still (K.ap₁ (K.ap₂ ()))
  still (K.ap₂ r) = solid r

outside : Presented i α witness → Empty
outside {i} (_ , q , p) with stays (still {i}) q
... | refl with argument p
...   | ()

-- A generic step at index r. The beta-reduced closure contains
-- the same r, independent of the two chosen arguments.
invoke : ∀ r x y → apply (code P r) x y B.≈ C base r x y
invoke r x y = B.via (compute {A = base} {B = up base} (C (up (up base)) (up (up r)) (up here) here) x y) (B.by-eq
  (trans (C-map σ (up (up base)) (up (up r)) (up here) here)
    (cong (λ z′ → C base z′ x y) drop)))
  where
  σ : Sub (Lift (Lift Slot)) Slot
  σ = slots (λ a → a) x y
  drop : subst σ (up (up r)) ≡ r
  drop = trans (subst-rename-fusion σ free (up r))
    (trans (subst-rename-fusion (σ ∘ free) free r) (subst-id r))

hides : r J.≈ k-unit → subst (test r) witness J.≈ k-var v
hides {r} q = J.via (J.stock (invoke r (k-var v) H)) (C-point q)

delivers : r J.≈ k-unit → Presented plus-compute reified (subst (test r) witness)
delivers {r} q = _ , G.to-normal (λ ()) (hides {r} q) , var v

Reflects : (I : Set) → (I → Tm) → Set
Reflects I row = ∀ {t T} → Strict L t T →
  (∀ k → Presented plus-compute reified (subst (test (row k)) t)) →
  Presented plus-compute reified t

live-row : ∀ {I : Set} {row : I → Tm} k → Avoids plus-compute (row k) → Reflects I row
live-row {row = r} k h {t} _ q = Test.reflect plus-compute (r k) {t} h (q k)

no-row : ∀ {I : Set} {row : I → Tm} → (∀ k → row k J.≈ k-unit) → Reflects I row → Empty
no-row {row = f} h q = outside (q checked (λ k → delivers {r = f k} (h k)))

-- For trees the dichotomy is decidable. A finite panel reflects
-- exactly when some row contains an occurrence of the free index.
index-of : Tree → Tm
index-of r = eval r (k-var z)

index-ok : ∀ t → Strict L (index-of t) k-unit-ty
index-ok t = T.typed t (ref z)

index-public : ∀ t → Public reified 0 (index-of t)
index-public hole = var z
index-public leaf = point
index-public (fork a b) = call unit (index-public a) (index-public b)

avoids : ∀ {t} → Live t → Avoids plus-compute (index-of t)
avoids d e h with J.unique (λ ()) (λ ()) (requires {z = k-var z} d (J.forward h))
... | ()

open import Wall1.CoverErase using (Index; there) renaming (here to first)

module Finite {n : Nat} (f : Index n → Tree) where
  search : ∀ {n} (g : Index n → Tree) → (Σ _ (λ k → Live (g k))) ⊎
            (∀ k → Builds leaf (g k))
  search {zero} g = inr (λ ())
  search {suc n} g with classify (g first)
  ... | open-path d = inl (first , d)
  ... | ground h with search (g ∘ there)
  ...   | inl (k , d) = inl (there k , d)
  ...   | inr q = inr (λ { first → h ; (there i) → q i })

  necessary : Reflects (Index n) (index-of ∘ f) → Σ _ (λ k → Live (f k))
  necessary h with search f
  ... | inl q = q
  ... | inr q = absurd (no-row {I = Index n} {row = index-of ∘ f} (λ k → erases {t = f k} {z = k-var z} (q k)) h)
    where
    absurd : ∀ {X : Set} → Empty → X
    absurd ()

  sufficient : (Σ _ (λ k → Live (f k))) → Reflects (Index n) (index-of ∘ f)
  sufficient (k , d) = live-row {I = Index n} {row = index-of ∘ f} k (avoids {t = f k} d)

-- Keep contextual arity two on BOTH sides of a test. A witness
-- of saturation can be taken on a different reduction path.
open import Wall1.FunIndexArity using (Saturated; CanSaturate; necessary; sufficient; lower-presented)
import Wall1.FunIndexArity as R
import Wall1.FunIndexGuard as U

fits : Public ar 0 r → Fits reified ar (test r)
fits q S = public-code {p = P} refl q
fits q P = var P
fits q v = var v
fits q w = var w
fits q z = var z
fits q Wall1.ReflectSelector.b = var _

forward : Public ar 0 r → Presented i reified a → Presented i ar (subst (test r) a)
forward {r} p (_ , h , q) = _ , U.move (test r) h , plug (fits p) q

recover : ∀ r → Avoids i r → CanSaturate i a →
          Presented i ar (subst (test r) a) → Presented i ar a
recover {i} {a} r h c q = sufficient c (Test.reflect i r {a} h (lower-presented q))

inspect : ∀ {r} → Public ar 0 r → Presented i ar a →
          Σ (CanSaturate i a) (λ _ → Presented i ar (subst (test r) a))
inspect p q = necessary q , forward p (lower-presented q)

-- Even at a live index one cannot discard this independent condition.
short : Public ar 0 r → Presented i ar (subst (test r) (k-var S))
short p = give (public-code {p = P} refl p)

short-fails : Presented i ar (k-var S) → Empty
short-fails = R.fails

saturated : Saturated S witness
saturated = R.example (R.fst (R.app (R.app (R.app R.global
  (R.lam R.owner (R.sig (R.app (R.var (λ ())) R.star) (R.app (R.var (λ ())) R.star))))
  (R.pair (R.sig (R.app (R.var (λ ())) R.star) (R.app (R.var (λ ())) R.star))
    (R.var (λ ())) (R.var (λ ())))) (R.var (λ ()))))

module Contextual {n : Nat} (f : Index n → Tree) where
  Works = ∀ {t T} → Strict L t T → CanSaturate plus-compute t →
          (∀ j → Presented plus-compute ar (subst (test (index-of (f j))) t)) →
          Presented plus-compute ar t

  enough : (Σ _ (λ k → Live (f k))) → Works
  enough (j , h) _ c q = recover (index-of (f j)) (avoids h) c (q j)

  needed : Works → Σ _ (λ k → Live (f k))
  needed h with Finite.search f f
  ... | inl p = p
  ... | inr q = impossible (outside (h checked (_ , K.done , saturated) (λ k →
    _ , G.to-normal (λ ()) (hides {r = index-of (f k)} (erases {t = f k} {z = k-var z} (q k))) , var v)))
    where
    impossible : ∀ {X : Set} → Empty → X
    impossible ()
