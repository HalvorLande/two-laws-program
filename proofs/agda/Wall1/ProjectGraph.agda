{-# OPTIONS --safe --without-K #-}

module Wall1.ProjectGraph where

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import LawV2.GenericSubstitutionNaturality
open import Wall1.FunIndexBackend using (C; d; F; C-map)
import Wall1.ConsumerSyntax as K
open K using (use; Empty)

open import Wall1.ProjectStep
open import Wall1.CompositionSyntax using (up; here)
import Wall1.CompositionSyntax as D
import Wall1.SpecializeDiamond as S

private variable
  V W : Set
  a b c x y t u : KTm V

import Wall1.FunIndexBackend as B
import Wall1.TransportJoin as J
import Wall1.TransportCongruence as G
open J using (_≈_)
open import Wall1.ProjectOld
open import Wall1.ReflectBackend using (_×_)
private variable
  r s z v w A H M : KTm V

import Wall1.ProjectSync as Y
import Wall1.ProjectPaths as P

-- All comparisons in this graph are in the OLD relation. The
-- carrier in the presentation need not be supplied to R.
data Result {V : Set} (r u x : KTm V) : Set where
  direct : r ≈ k-unit → u ≈ x → Result r u x
  coded : ∀ {A y} → u ≈ C A r x y → Result r u x

-- Independent presentations can even have unrelated carriers.
private
  change : r ≈ s → x ≈ a → C A r x y ≈ C A s a y
  change h k = G.apps (G.apps J.same k) (G.apps (G.apps J.same h) J.same)

  head : C A r x y ≈ C H r a b → x ≈ a
  head (J.join t p q) with B.view-C p | B.view-C q
  ... | B.hold k _ | B.hold l _ = J.join _ k l
  ... | B.gone _ h | _ =
    J.via (J.back (B.C-point (J.forward h))) (J.via (J.join t p q) (B.C-point (J.forward h)))
  ... | B.hold _ _ | B.gone _ h =
    J.via (J.back (B.C-point (J.forward h))) (J.via (J.join t p q) (B.C-point (J.forward h)))

functional : Result r u x → Result r u y → x ≈ y
functional (direct _ k) (direct _ l) = J.via (J.back k) l
functional (direct h k) (coded l) = J.via (J.back k) (J.via l (B.C-point h))
functional (coded k) (direct h l) = J.via (J.back (J.via k (B.C-point h))) l
functional (coded k) (coded l) = head (J.via (J.back k) l)

transport : r ≈ s → u ≈ v → x ≈ a → Result r u x → Result s v a
transport h k l (direct p q) = direct (J.via (J.back h) p) (J.via (J.back k) (J.via q l))
transport h k l (coded p) = coded (J.via (J.back k) (J.via p (change h l)))

realize : Result r u x → Join (R r u) x
realize (direct h k) = Y.at h k
realize (coded p) = Y.recover p

-- Classify every reduct by whether the outer R has fired.
data State {V : Set} (r u : KTm V) : KTm V → Set where
  waiting : ∀ {s v} → Old s → Old v → r ≈ s → u ≈ v → State r u (R s v)
  finished : ∀ {x} → Old x → Result r u x → State r u x

private
  evolve : State r u a → Step a b → State r u b
  evolve (waiting _ k i p) reset = finished k (direct i p)
  evolve (waiting _ ((_ , h) , _) i p) read =
    finished h (transport (J.back i) (J.back p) J.same (coded J.same))
  evolve (waiting _ _ _ _) (ap₁ (ap₁ ()))
  evolve (waiting h k i p) (ap₁ (ap₂ q)) with plain q h
  ... | e , o = waiting o k (J.via i (J.forward (K.more e K.done))) p
  evolve (waiting h k i p) (ap₂ q) with plain q k
  ... | e , o = waiting h o i (J.via p (J.forward (K.more e K.done)))
  evolve (finished h k) q with plain q h
  ... | e , o = finished o (transport J.same J.same (J.forward (K.more e K.done)) k)

  trace : State r u a → Steps a b → State r u b
  trace h done = h
  trace h (more p ps) = trace (evolve h p) ps

  compare : State r u a → State r u b → Join a b
  compare (waiting _ _ h k) (waiting _ _ l m) =
    extend (G.apps (G.apps J.same (J.via (J.back h) l)) (J.via (J.back k) m))
  compare (waiting _ _ h k) (finished _ e) = realize (transport h k J.same e)
  compare (finished _ e) (waiting _ _ h k) = back (realize (transport h k J.same e))
  compare (finished _ e) (finished _ f) = extend (functional e f)

initial : Old r → Old u → State r u (R r u)
initial h k = waiting h k J.same J.same

-- This entire class of sources is confluent with no termination,
-- shape, or prior image membership assumption whatsoever.
peak : Old r → Old u → P.Peak (R r u)
peak h k p q = compare (trace (initial h k) p) (trace (initial h k) q)

exact : Old r → Old u → Old x → Join (R r u) x → Result r u x
exact h k l (join z p q) with trace (initial h k) p
... | finished _ e = transport J.same J.same (J.back (J.forward (sequence q l))) e
... | waiting _ _ _ _ = impossible q l
  where
  impossible : ∀ {V} {a s v : KTm V} → Steps a (R s v) → Old a → Result r u x
  impossible done ((() , _) , _)
  impossible (more p ps) h = impossible ps (Agda.Builtin.Sigma.snd (plain p h))

-- Any two single calls agree precisely when their two arguments
-- agree pairwise or they return a common old result.
open import LawV2.SelfContainmentGenerativity using (_⊎_; inl; inr)

Agreement : KTm V → KTm V → KTm V → KTm V → Set
Agreement r u s v = ((r ≈ s) × (u ≈ v)) ⊎
  (Σ _ λ x → Old x × Result r u x × Result s v x)

criterion : Old r → Old u → Old s → Old v → Join (R r u) (R s v) → Agreement r u s v
criterion h k l m (join z p q) with trace (initial h k) p | trace (initial l m) q
... | waiting _ _ i j | waiting _ _ a b = inl (J.via i (J.back a) , J.via j (J.back b))
... | waiting _ _ _ _ | finished ((() , _) , _) _
... | finished ((() , _) , _) _ | waiting _ _ _ _
... | finished o a | finished _ b = inr (_ , o , a , b)

agree : Agreement r u s v → Join (R r u) (R s v)
agree (inl (i , j)) = extend (G.apps (G.apps J.same i) j)
agree (inr (_ , o , a , b)) = P.sufficient (P.original o) (realize a) (back (realize b))

specialize : (σ : Sub V W) {r u x : KTm V} → Result r u x →
             Result (subst σ r) (subst σ u) (subst σ x)
specialize σ (direct h k) = direct (G.move σ h) (G.move σ k)
specialize σ {r} {_} {x} (coded {A} {y} p) = coded (J.via (G.move σ p) (G.by-eq (C-map σ A r x y)))

-- A free first coordinate is a separating test of the index guard.
private
  to-name : {i : V} {A r x y : KTm V} → C A r x y ≈ k-var i → r ≈ k-unit
  to-name (J.join _ _ (K.more () _))
  to-name (J.join _ p K.done) with B.view-C p
  ... | B.gone _ h = J.forward h

  indices : {i : V} {A H s r y b : KTm V} →
            C A s (k-var i) y ≈ C H r (k-var i) b → s ≈ r
  indices (J.join t p q) with B.view-C p | B.view-C q
  ... | B.hold _ (B.open-d l _) | B.hold _ (B.open-d k _) = J.join _ l k
  ... | B.hold _ (B.fired _ l) | B.hold _ (B.fired _ k) = J.join _ l k
  ... | B.hold _ (B.erased _ l) | B.hold _ (B.erased _ k) = J.join _ l k
  ... | B.gone _ h | _ = J.via (J.forward h)
    (J.back (to-name (J.via (J.back (J.join t p q)) (B.C-point (J.forward h)))))
  ... | B.hold _ _ | B.gone _ h = J.via
    (to-name (J.via (J.join t p q) (B.C-point (J.forward h)))) (J.back (J.forward h))

index-forced : {i : V} {A r s y : KTm V} → Old r → Old (C A s (k-var i) y) →
               Join (R r (C A s (k-var i) y)) (k-var i) → r ≈ s
index-forced h k p with exact h k tt p
... | direct e q = J.via e (J.back (to-name q))
... | coded q = J.back (indices q)

index-enough : r ≈ s → Join (R r (C A s x y)) x
index-enough h = realize (coded (change (J.back h) J.same))
