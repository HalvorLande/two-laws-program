{-# OPTIONS --safe --without-K #-}

module Wall1.BehavePoint where

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.GenericSubstitutionNaturality
import Wall1.ConsumerSyntax as K
open import Wall1.ProjectStep
import Wall1.ProjectOld as O
open O using (Old)
import Wall1.ProjectPaths as P
import Wall1.RepresentStrip as L
import Wall1.ProjectSub as U
open import Wall1.CompositionSyntax using (here; up; cut; one; under; drop)
import Wall1.TransportJoin as J
open J using (_≈_)
import Wall1.TransportCongruence as G
open import Wall1.ReflectBackend using (_×_)

private variable
  V W Z : Set
  a b c d f g i j r s t u v w x y z A B : KTm V

open import Wall1.FunIndexBackend using (C)
import Wall1.ProjectPeak as F

-- Recoverability from every finite reduct. This is compatible with
-- an infinite path that always ignores an available contraction.
Must : KTm V → KTm V → Set
Must {V} t a = ∀ {u : KTm V} → Steps t u → Steps u a

Stable : KTm V → Set
Stable t = Must t k-unit

delay constant : KTm V → KTm V
delay v = k-lam k-unit-ty (R here (up v))
constant v = k-lam k-unit-ty (up v)

inert : (∀ {u} → Step a u → K.Empty) → Must a a
inert h done = done
inert h (more e _) with h e
... | ()

single : ∀ {i : V} → Must (k-var i) (k-var i)
single = inert (λ ())

point : Stable {V} k-unit
point = inert (λ ())

later : Must t a → Steps t u → Must u a
later h p q = h (append p q)

peak : Must t a → P.Peak t
peak h p q = join _ (h p) (h q)

finish : (∀ {u} → Step a u → K.Empty) → Join t a → Steps t a
finish n (join _ p done) = p
finish n (join _ _ (more e _)) with n e
... | ()

recover : (∀ {u} → Step a u → K.Empty) → P.Peak t → Steps t a → Must t a
recover n h p q = finish n (h q p)

-- Old conversion permits reductions under the lambda before beta.
normal : (∀ {u} → Step a u → K.Empty) → t ≈ u → Must u a → Must t a
normal n e h p with L.simulate e p
... | _ , q , g = finish n (L.left (J.back g) (forward (h q)))

change : t ≈ u → Must u k-unit → Must t k-unit
change = normal (λ ())

-- Direct read is reproducible inside the payload once its index
-- can reach the point. Here even a single successful path suffices.
collapse : Steps r k-unit → Steps (C A r x y) x
collapse p = append (inside (λ s → ap₂ (ap₁ (ap₂ s))) p) F.point

-- Every reduct can continue into the cone of the original payload.
-- No typing, confluence or normalization of the payload is assumed.
cofinal : Stable r → Steps (R r t) u → Join u t
cofinal h done = forward (append (inside (λ e → ap₁ (ap₂ e)) (h done)) (once reset))
cofinal h (more reset p) = back (forward p)
cofinal h (more read p) = back (forward (append (collapse (h done)) p))
cofinal h (more (ap₁ (ap₁ ())) _)
cofinal h (more (ap₁ (ap₂ e)) p) = cofinal (later h (once e)) p
cofinal h (more (ap₂ e) p) with cofinal h p
... | join _ l r = join _ l (more e r)

project : Stable r → Must t a → Must (R r t) a
project h k p with cofinal h p
... | join _ l r = append l (k r)

-- A stable index makes the outer call confluent iff its payload is.
lift-peak : Stable r → P.Peak t → P.Peak (R r t)
lift-peak h k p q = P.sufficient k (cofinal h p) (back (cofinal h q))

reach : Steps r k-unit → Steps (R r t) t
reach p = append (inside (λ e → ap₁ (ap₂ e)) p) (once reset)

beta-delay : Step (k-app (delay t) r) (R r t)
beta-delay {t = t} {r} = cast (K.unpack t r) beta
  where
  cast : ∀ {a b} → a ≡ b → Step (k-app (delay t) r) (R r a) →
         Step (k-app (delay t) r) (R r b)
  cast refl s = s

expose : k-app (delay t) r ≈ R r t
expose {t = t} {r} = J.via (J.forward (K.more K.beta K.done))
  (G.apps J.same (G.by-eq (K.unpack t r)))

ignore : k-app (constant t) r ≈ t
ignore {t = t} {r} = J.via (J.forward (K.more K.beta K.done)) (G.by-eq (K.unpack t r))

-- The conclusion is valid even if a is not normal. Switch to
-- the actual beta step and use the asymmetric strip on its rival.
enough : Stable r → Must t a → Must (k-app (delay t) r) a
enough {r = r} {t = t} h k p with L.strip (K.more K.beta K.done) p
... | _ , l , q rewrite K.unpack t r = append (O.embed q) (project h k l)

private
  force : ∀ {i : V} {r : KTm V} → Steps (R r (k-var i)) (k-var i) → Steps r k-unit
  force (more reset _) = done
  force (more (ap₁ (ap₁ ())) _)
  force (more (ap₁ (ap₂ p)) q) = more p (force q)
  force (more (ap₂ ()) _)

necessary : ∀ {i : V} {r : KTm V} → Steps (k-app (delay (k-var i)) r) (k-var i) →
            Steps r k-unit
necessary h = force (finish (λ ()) (L.left expose (forward h)))

needed : ∀ {i : V} {r : KTm V} → Must (k-app (delay (k-var i)) r) (k-var i) → Stable r
needed h p = force (h (more beta-delay (inside (λ e → ap₁ (ap₂ e)) p)))

sub-delay : (σ : Sub V W) (t : KTm V) → subst σ (delay t) ≡ delay (subst σ t)
sub-delay σ t rewrite under σ t = refl
