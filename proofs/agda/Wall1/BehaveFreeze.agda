{-# OPTIONS --safe --without-K #-}

module Wall1.BehaveFreeze where

open import Agda.Builtin.Equality using (_≡_; refl)
open import LawV2.GenericSubstitutionNaturality
import Wall1.ConsumerSyntax as K
open K using (Empty; use)
open import Wall1.ProjectStep
open import Wall1.CompositionSyntax using (up; under)
open import Wall1.ProjectOld using (Old)
import Wall1.ProjectPaths as P
import Wall1.TransportJoin as J
import Wall1.RepresentStrip as S
import Wall1.BehavePoint as F
open F using (Stable)
import Wall1.BehaveBoundary as B
open B using (probe)

private variable
  V W : Set
  a b t u : KTm V

-- Raw syntax throughout. Suspending every application head and
-- projection scrutinee at a fresh Unit name yields a normal term.
-- No intrinsic typing of the suspended eliminator is asserted.
suspend : V → KTm V → KTm V
suspend i a = use (k-lam k-unit-ty k-unit-ty) a (k-var i)

freeze : V → KTm V → KTm V
freeze i (k-var j) = k-var j
freeze i (k-sort n) = k-sort n
freeze i (k-global n) = k-global n
freeze i k-unit = k-unit
freeze i k-unit-ty = k-unit-ty
freeze i (k-app f x) = k-app (suspend i (freeze i f)) (freeze i x)
freeze i (k-lam A y) = k-lam (freeze i A) (freeze (free i) y)
freeze i (k-pi A y) = k-pi (freeze i A) (freeze (free i) y)
freeze i (k-sigma A y) = k-sigma (freeze i A) (freeze (free i) y)
freeze i (k-pair A x y) = k-pair (freeze i A) (freeze i x) (freeze i y)
freeze i (k-fst p) = k-fst (suspend i (freeze i p))
freeze i (k-snd p) = k-snd (suspend i (freeze i p))

Normal : KTm V → Set
Normal {V} t = ∀ {u : KTm V} → Step t u → Empty

private
  static : ∀ i → Normal a → Normal (suspend i a)
  static i h (ap₁ (ap₁ (ap₁ ())))
  static i h (ap₁ (ap₁ (ap₂ (lam₁ ()))))
  static i h (ap₁ (ap₁ (ap₂ (lam₂ ()))))
  static i h (ap₁ (ap₂ p)) = h p
  static i h (ap₂ ())

frozen : (i : V) (t : KTm V) → Normal (freeze i t)
frozen i (k-var _) ()
frozen i (k-sort _) ()
frozen i (k-global _) ()
frozen i k-unit ()
frozen i k-unit-ty ()
frozen i (k-app f x) (ap₁ p) = static i (frozen i f) p
frozen i (k-app f x) (ap₂ p) = frozen i x p
frozen i (k-lam A y) (lam₁ p) = frozen i A p
frozen i (k-lam A y) (lam₂ p) = frozen (free i) y p
frozen i (k-pi A y) (pi₁ p) = frozen i A p
frozen i (k-pi A y) (pi₂ p) = frozen (free i) y p
frozen i (k-sigma A y) (sum₁ p) = frozen i A p
frozen i (k-sigma A y) (sum₂ p) = frozen (free i) y p
frozen i (k-pair A x y) (pair₀ p) = frozen i A p
frozen i (k-pair A x y) (pair₁ p) = frozen i x p
frozen i (k-pair A x y) (pair₂ p) = frozen i y p
frozen i (k-fst p) (pr₁ h) = static i (frozen i p) h
frozen i (k-snd p) (pr₂ h) = static i (frozen i p) h

-- Old steps treat R as inert. Only E at the point is needed
-- in the path from the closed translation to its original.
private
  unwrap : (σ : Sub V W) (i : V) → σ i ≡ k-unit → ∀ t →
           S.OldSteps (subst σ (suspend i t)) (subst σ t)
  unwrap σ i h t rewrite h = K.more (K.compute refl) K.done

  lifted : (σ : Sub V W) (i : V) → σ i ≡ k-unit → lift-sub σ (free i) ≡ k-unit
  lifted σ i h = cong up h

thaw : (σ : Sub V W) (i : V) → σ i ≡ k-unit → (t : KTm V) →
       S.OldSteps (subst σ (freeze i t)) (subst σ t)
thaw σ i h (k-var _) = K.done
thaw σ i h (k-sort _) = K.done
thaw σ i h (k-global _) = K.done
thaw σ i h k-unit = K.done
thaw σ i h k-unit-ty = K.done
thaw σ i h (k-app f x) = J.append
  (J.inside K.ap₁ (J.append (unwrap σ i h (freeze i f)) (thaw σ i h f)))
  (J.inside K.ap₂ (thaw σ i h x))
thaw σ i h (k-lam A y) = J.append (J.inside K.lam₁ (thaw σ i h A))
  (J.inside K.lam₂ (thaw (lift-sub σ) (free i) (lifted σ i h) y))
thaw σ i h (k-pi A y) = J.append (J.inside K.pi₁ (thaw σ i h A))
  (J.inside K.pi₂ (thaw (lift-sub σ) (free i) (lifted σ i h) y))
thaw σ i h (k-sigma A y) = J.append (J.inside K.sum₁ (thaw σ i h A))
  (J.inside K.sum₂ (thaw (lift-sub σ) (free i) (lifted σ i h) y))
thaw σ i h (k-pair A x y) = J.append (J.inside K.pair₀ (thaw σ i h A))
  (J.append (J.inside K.pair₁ (thaw σ i h x)) (J.inside K.pair₂ (thaw σ i h y)))
thaw σ i h (k-fst p) = J.inside K.pr₁ (J.append (unwrap σ i h (freeze i p)) (thaw σ i h p))
thaw σ i h (k-snd p) = J.inside K.pr₂ (J.append (unwrap σ i h (freeze i p)) (thaw σ i h p))

-- Supply just the marker. Keep the fresh comparison tag and
-- all existing data variables unchanged.
pack : KTm V → KTm (Lift V)
pack t = freeze bound (up t)

unpack : (t : KTm V) → S.OldSteps (subst (K.one k-unit) (pack t)) t
unpack t with thaw (K.one k-unit) bound refl (up t)
... | p rewrite K.unpack t k-unit = p

close : Sub (Lift (Lift V)) (Lift V)
close = lift-sub (K.one k-unit)

old : ∀ (i : Lift (Lift V)) → Old (close i)
old bound = tt
old (free bound) = tt
old (free (free i)) = tt

sample : KTm V → KTm (Lift (Lift V))
sample t = probe (pack t) (pack t)

before : ∀ (t : KTm V) → Stable (sample t)
before t = B.diagonal (F.peak (F.inert (frozen bound (up t))))

private
  expose : (t : KTm V) → subst close (sample t) ≡
           probe (subst (K.one k-unit) (pack t)) (subst (K.one k-unit) (pack t))
  expose t rewrite under (K.one k-unit) (pack t) = refl

-- Confluence of an arbitrary raw source is equivalent to stability
-- of the translated probe after this one old assignment.
necessary : (t : KTm V) → Stable (subst close (sample t)) → P.Peak t
necessary t h rewrite expose t = S.peak (J.back (J.forward (unpack t))) (B.reflect-peak h)

sufficient : (t : KTm V) → P.Peak t → Stable (subst close (sample t))
sufficient t h rewrite expose t = B.diagonal (S.peak (J.forward (unpack t)) h)

failure : Stable (subst close (sample (B.raw {Empty}))) → Empty
failure h = B.fork (necessary B.raw h)
