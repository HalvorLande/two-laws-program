{-# OPTIONS --safe --without-K #-}

module Wall1.GenericImage where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.GenericSubstitutionNaturality
open import Wall1.SpecializeDiamond
import Wall1.ConsumerSyntax as K
import Wall1.CompositionSyntax as C
import Wall1.SpecializeInert as I
open import Wall1.ForkTree
open import Wall1.ForkFactor using (Slot; P; m; assign; family; action; clean; change; substitute)
open import Wall1.ForkSyntax using (Live)
open import Wall1.GenericMark using (unpack; undo)
import Wall1.ForkLift as L


private variable
  V W : Set
  t s : Tree
  g z : KTm V

-- The family seen after a completely arbitrary further substitution
-- has the form action t g = λ x. g (t x). The head g is not named.
external : (σ : Sub V W) (t : Tree) (g : KTm V) →
           subst σ (action t g) ≡ action t (subst σ g)
external σ t g = cong (k-lam k-unit-ty)
  (cong₂ k-app (C.under σ g) (subst-eval (lift-sub σ) t (k-var bound)))

private
  body : KTm V → KTm (Lift V)
  body (k-lam _ a) = a
  body _ = k-unit

  peel : ∀ {A : KTm V} {a z} → k-lam A a ↠ z → a ↠ body z
  peel stop = stop
  peel (step (lam p q) rest) = step q (peel rest)

  entry : KTm V → KTm (Lift V)
  entry g = k-app (C.up g) (k-var bound)

  opened : ∀ t (g : KTm V) →
           subst (swap t) (entry g) ≡ k-app (C.up g) (pat t)
  opened t g = cong (λ a → k-app a (pat t))
    (trans (subst-rename-fusion (swap t) free g)
      (trans (sym (subst-rename-fusion id-sub free g)) (subst-id _)))

  cast : ∀ {x y z : KTm V} → x ≡ y → y ↠ z → x ↠ z
  cast refl h = h

-- Unpack all occurrences of the bound argument, including beneath
-- binders introduced by g. Reinsert s wherever the argument occurred.
retarget : Live t → Tree → KTm V → KTm V
retarget d s z = k-lam k-unit-ty (subst (swap s) (unpack d (body z)))

replay : (d : Live t) (s : Tree) (g : KTm V) →
         action t g ↠ z → action s g ↠ retarget d s z
replay {t = t} d s g h with L.pull-many {σ = swap t} (quiet t) (entry g)
  (cast (opened t g) (peel h))
... | v , r , e rewrite trans (cong (unpack d) (sym e)) (undo d v) = under (lam unitTy)
  (cast (sym (opened s g)) (under (plug {σ = swap s} {τ = swap s} (λ i → stay (swap s i))) r))

-- Every post-map is allowed, including maps that identify variables
-- or introduce new redexes. Domains consist of actual forward reducts.
post : (ρ : Sub V W) (t : Tree) (g : KTm V) {z : KTm V} →
       action t g ↠ z → action t (subst ρ g) ↠ subst ρ z
post ρ t g h = cast (sym (external ρ t g))
  (under (plug {σ = ρ} {τ = ρ} (λ i → stay (ρ i))) h)

natural : (d : Live t) (s : Tree) (ρ : Sub V W) (g : KTm V) {z : KTm V} →
          action t g ↠ z → subst ρ (retarget d s z) ≈ retarget d s (subst ρ z)
natural {t = t} d s ρ g h = meet′ (post ρ s g (replay d s g h))
                                     (replay d s _ (post ρ t g h))
  where
  meet′ : ∀ {a b c : KTm _} → a ↠ b → a ↠ c → b ≈ c
  meet′ p q = via (back (forward p)) (forward q)

-- The response is intrinsic to a conversion class of attainable
-- families even when no normal form exists for either representative.
descend : (d : Live t) (s : Tree) (g h : KTm V) →
          action t g ≈ action t h → action s g ≈ action s h
descend d s g h (meet z p q) = meet _ (replay d s g p) (replay d s h q)

coherent : (d : Live t) (s : Tree) (g h : KTm V) {x y : KTm V} →
           action t g ↠ x → action t h ↠ y → x ≈ y →
           retarget d s x ≈ retarget d s y
coherent d s g h p q e = via (back (forward (replay d s g p)))
  (via (descend d s g h (via (forward p) (via e (back (forward q)))))
       (forward (replay d s h q)))

-- Equality of observations for all possible post-maps implies a
-- response precisely when t is live or the requested tree is t itself.
open import Wall1.ForkKernels using (classify; open-path; ground)
open import Wall1.SpecializeInspect using (Decision; yes; no)
open import Wall1.GenericRight using (required; unit)

Intrinsic : Tree → Tree → Set₁
Intrinsic t s = ∀ {V : Set} (g h : KTm V) → action t g ≈ action t h → action s g ≈ action s h

data Possible (t s : Tree) : Set where
  live : Live t → Possible t s
  equal-trees : t ≡ s → Possible t s

fixed : Builds point t → (c : Tree) → (t [ c ]) ≡ t
fixed copy c = refl
fixed const c = refl
fixed (node a b) c = cong₂ fork (fixed a c) (fixed b c)

-- Witness the failure with P and λ_. P(t(*)) for ground t.
ground-only : Builds point t → Intrinsic t s → t ≡ s
ground-only {t} {s} h r with required t s (family P s)
  (via (by-eq (change (assign t) P s)) (r (family P t) (k-var P)
     (via (substitute t t P) (by-eq (cong (family P) (fixed h t))))))
... | c , eq = trans (sym (fixed h c)) eq

class : Intrinsic t s → Possible t s
class {t} h with classify t
... | open-path d = live d
... | ground g = equal-trees (ground-only g h)

suffices : Possible t s → Intrinsic t s
suffices {s = s} (live d) = descend d s
suffices (equal-trees refl) g h e = e

possible? : (t s : Tree) → Decision (Possible t s)
possible? t s with classify t
... | open-path d = yes (live d)
... | ground g with equal t s
... | yes e = yes (equal-trees e)
... | no f = no (λ p → f (ground-only g (suffices p)))
