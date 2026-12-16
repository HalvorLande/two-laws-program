{-# OPTIONS --safe --without-K #-}

module Wall1.BehaveBoundary where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import LawV2.GenericSubstitutionNaturality
import Wall1.ConsumerSyntax as K
open K using (Empty; use)
open import Wall1.ProjectStep
open import Wall1.ProjectOld using (Old)
open import Wall1.CompositionSyntax using (here; up)
open import Wall1.FunIndexBackend using (C; d)
import Wall1.ProjectSub as U
import Wall1.ProjectPaths as P
import Wall1.ProjectKlop as B
import Wall1.TransportJoin as J
import Wall1.RepresentSound as D
import Wall1.RepresentClosure as L
import Wall1.RepresentStrip
import Wall1.RepresentProbe as T
import Wall1.BehavePoint as F
open F using (delay; Stable; Must)

private variable
  V W : Set
  a b f i t u v w x y A : KTm V

-- A free payload gives a normal lambda with a stuck read. It has no
-- common reduct with ANY old expression, including via old expansion.
private
  frozen : ∀ {i : V} {t} → Step (delay (k-var i)) t → Empty
  frozen (lam₁ ())
  frozen (lam₂ (ap₁ (ap₁ ())))
  frozen (lam₂ (ap₁ (ap₂ ())))
  frozen (lam₂ (ap₂ ()))

no-old : ∀ {i : V} {a} → Old a → Join (delay (k-var i)) a → Empty
no-old h p with D.old-below h (F.finish frozen (back p))
... | _ , ((() , _) , _)

no-representative : ∀ {i : V} {a} → L.Represents (delay (k-var i)) a → Empty
no-representative h = no-old (L.old-output h) (L.realize h)

different : ∀ {i j : V} →
  Join (k-app (delay (k-var i)) (k-var j)) (k-app (F.constant (k-var i)) (k-var j)) → Empty
different p with F.necessary (F.finish (λ ()) (back (Wall1.RepresentStrip.left F.ignore (back p))))
... | more () _

-- The fresh probe now tests a stronger condition. Each pair of
-- independent descendants must still have a common reduct. No typing
-- or confluence is assumed on either input.
Together : KTm V → KTm V → Set
Together {V} t u = ∀ {a b : KTm V} → Steps t a → Steps u b → Join a b

probe : KTm V → KTm V → KTm (Lift V)
probe t u = T.check (up t) (up u)

private
  move : Steps t a → Steps u b → Steps (probe t u) (probe a b)
  move p q = append
    (inside (λ h → ap₁ (ap₂ (ap₂ h))) (inside (U.ren free) p))
    (inside (λ h → ap₂ (ap₂ (ap₁ (ap₂ (ap₂ h))))) (inside (U.ren free) q))

accept : Join t u → Steps (probe t u) k-unit
accept (join _ p q) = append (move p q) (once read)

detect : Steps (probe t u) k-unit → Join t u
detect {t = t} {u} h = T.detect {A = k-unit-ty} {t} {u}
  (_ , ((tt , tt) , tt) , inside lam₂ h)

forced : Stable (probe t u) → Together t u
forced h p q = detect (h (move p q))

private
  -- Before the read, the fresh tag blocks the inner computation
  -- and reset. Thus only the two payloads can change.
  chase : ∀ {a b w : KTm (Lift V)} → Together a b →
          Steps (T.check a b) w → Steps w k-unit
  chase h done with h done done
  ... | join _ p q = append (inside (λ s → ap₁ (ap₂ (ap₂ s))) p)
    (append (inside (λ s → ap₂ (ap₂ (ap₁ (ap₂ (ap₂ s))))) q) (once read))
  chase h (more read p) = F.point p
  chase h (more (ap₁ (ap₁ ())) _)
  chase h (more (ap₁ (ap₂ (ap₁ ()))) _)
  chase h (more (ap₁ (ap₂ (ap₂ p))) ps) = chase (λ l r → h (more p l) r) ps
  chase h (more (ap₂ (ap₁ (ap₁ (ap₁ ())))) _)
  chase h (more (ap₂ (ap₁ (ap₁ (ap₂ (lam₁ ()))))) _)
  chase h (more (ap₂ (ap₁ (ap₁ (ap₂ (lam₂ ()))))) _)
  chase h (more (ap₂ (ap₁ (ap₂ ()))) _)
  chase h (more (ap₂ (ap₂ (ap₂ ()))) _)
  chase h (more (ap₂ (ap₂ (ap₁ (ap₂ (ap₁ ()))))) _)
  chase h (more (ap₂ (ap₂ (ap₁ (ap₂ (ap₂ p))))) ps) = chase (λ l r → h l (more p r)) ps
  chase h (more (ap₂ (ap₂ (ap₁ (ap₁ (ap₂ (lam₁ ())))))) _)
  chase h (more (ap₂ (ap₂ (ap₁ (ap₁ (ap₂ (lam₂ ())))))) _)
  chase h (more (ap₂ (ap₂ (ap₁ (ap₁ (ap₁ (ap₁ ())))))) _)
  chase h (more (ap₂ (ap₂ (ap₁ (ap₁ (ap₁ (ap₂ (lam₁ ()))))))) _)
  chase h (more (ap₂ (ap₂ (ap₁ (ap₁ (ap₁ (ap₂ (lam₂ (pi₁ ())))))))) _)
  chase h (more (ap₂ (ap₂ (ap₁ (ap₁ (ap₁ (ap₂ (lam₂ (pi₂ ())))))))) _)

  pull : ∀ {w : KTm (Lift V)} (t : KTm V) → Steps (up t) w →
         Σ _ λ v → Σ (Steps t v) λ _ → up v ≡ w
  pull t done = t , done , refl
  pull t (more p ps) with U.pull free U.lift t p refl
  ... | a , h , refl with pull a ps
  ... | b , k , e = b , more h k , e

  lift : Together t u → Together (up t) (up u)
  lift {t = t} {u} h p q with pull t p | pull u q
  ... | _ , l , refl | _ , r , refl = respect (U.ren free) (h l r)

sufficient : Together t u → Stable (probe t u)
sufficient h = chase (lift h)

-- In particular, duplicating a term behind a fresh neutral head
-- reflects exactly confluence at that source.
diagonal : P.Peak t → Stable (probe t t)
diagonal = sufficient

reflect-peak : Stable (probe t t) → P.Peak t
reflect-peak = forced

-- ProjectKlop supplies a closed raw peak k with two incompatible
-- branches. Its use here asserts no intrinsic typing for self-application.
raw : KTm V
raw = B.F B.X

fork : P.Peak (raw {V}) → Empty
fork h with h B.first B.second
... | join _ l r = B.apart l r

-- A successful reduction to the point need not survive a competing
-- choice of steps. This gap is visible on an actual delayed call.
weak : KTm (Lift V)
weak = probe raw B.e

may : Steps (weak {V}) k-unit
may = accept (forward B.first)

unstable : Stable (weak {V}) → Empty
unstable h with forced h B.second done
... | join _ l r = B.apart r l

call-may : ∀ {i : Lift V} → Steps (k-app (delay (k-var i)) weak) (k-var i)
call-may = more F.beta-delay (F.reach may)

call-fails : ∀ {i : Lift V} → Must (k-app (delay (k-var i)) weak) (k-var i) → Empty
call-fails h = unstable (F.needed h)

-- Even keeping the neutral tag fixed, replacing one data name by
-- an arbitrary raw term does not preserve stability. Applied to
-- the diagonal probe, this replacement would imply confluence of
-- every possible image. The chosen image is not certified.
module Substitution (i : V) where
  sample : KTm (Lift V)
  sample = probe (k-var i) (k-var i)

  before : Stable sample
  before = diagonal (F.peak F.single)

  criterion : (σ : Sub V W) → Stable (subst (lift-sub σ) sample) → P.Peak (σ i)
  criterion σ = reflect-peak

  converse : (σ : Sub V W) → P.Peak (σ i) → Stable (subst (lift-sub σ) sample)
  converse σ = diagonal

  bad : Sub V V
  bad _ = raw

  after : Stable (subst (lift-sub bad) sample) → Empty
  after h = fork (criterion bad h)

-- The converse phenomenon occurs after supplying the test function.
-- If the two tags are stable points, every finite reduction of the
-- application can still reach the point. This covers competing
-- reductions under the binder before an actual beta step.
private
  redex : Stable (k-app (k-lam {V} k-unit-ty k-unit) k-unit)
  redex = F.change (J.forward (K.more K.beta K.done)) F.point

  inner : Stable i → Stable (d k-unit-ty i k-unit)
  inner h done = append (inside (λ p → ap₁ (ap₂ p)) (h done)) (more (ap₁ compute) (once beta))
  inner h (more (ap₁ compute) ps) = redex ps
  inner h (more (ap₁ (ap₂ p)) ps) = inner (F.later h (once p)) ps
  inner h (more (ap₂ ()) _)
  inner h (more (ap₁ (ap₁ (ap₂ (lam₁ ())))) _)
  inner h (more (ap₁ (ap₁ (ap₂ (lam₂ ())))) _)
  inner h (more (ap₁ (ap₁ (ap₁ (ap₁ ())))) _)
  inner h (more (ap₁ (ap₁ (ap₁ (ap₂ (lam₁ ()))))) _)
  inner h (more (ap₁ (ap₁ (ap₁ (ap₂ (lam₂ (pi₁ ())))))) _)
  inner h (more (ap₁ (ap₁ (ap₁ (ap₂ (lam₂ (pi₂ ())))))) _)

  outer : Stable i → Stable (use A k-unit i)
  outer h done = append (inside ap₂ (h done)) (once compute)
  outer h (more compute ps) = F.point ps
  outer h (more (ap₁ (ap₁ (ap₁ ()))) _)
  outer h (more (ap₁ (ap₁ (ap₂ _))) ps) = outer h ps
  outer h (more (ap₁ (ap₂ ())) _)
  outer h (more (ap₂ p) ps) = outer (F.later h (once p)) ps

  contract : k-app (T.test A t u) f J.≈
             R (k-app f t) (C k-unit-ty (k-app f u) k-unit k-unit)
  contract {A = A} {t} {u} {f} = J.via (J.forward (K.more K.beta K.done)) rest
    where
    rest : subst (K.one f) (probe t u) J.≈
           R (k-app f t) (C k-unit-ty (k-app f u) k-unit k-unit)
    rest rewrite K.unpack t f | K.unpack u f = J.same

applied : Stable (k-app f t) → Stable (k-app f u) → Stable (k-app (T.test A t u) f)
applied p q = F.change contract (F.project p (outer (inner q)))

constant : Stable (k-app (T.test A t u) (k-lam A k-unit))
constant = applied (F.change (J.forward (K.more K.beta K.done)) F.point)
                   (F.change (J.forward (K.more K.beta K.done)) F.point)
