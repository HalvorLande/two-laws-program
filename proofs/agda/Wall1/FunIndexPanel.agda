{-# OPTIONS --safe --without-K #-}

module Wall1.FunIndexPanel where

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import LawV2.GenericSubstitutionNaturality
open import Wall1.ReflectFixed using (extend)
open import Wall1.CompositionSyntax using (here; up)
import Wall1.ConsumerSyntax as K
open K using (Step; Steps; use; Empty; Theory; stock; plus-compute)

open import Wall1.ReflectSelector using (Slot; P; v; w; S; z; b; ar; choose)
open import Wall1.CoverErase using (base; selector; L; ref; select; apply)
open import Wall1.FunIndexPublic
open import Wall1.FunIndexGuard using (Avoids; follow)
open import Wall1.FunIndexReflection using (code; Dec; hit; miss; module Row; public-code)
open import Wall1.FunIndexBackend using (C; C-ok; C-point; C-map; constant-use)
open import Wall1.ReflectReduction using (Strict; Typed)
import Wall1.ReflectReduction as D
import Wall1.CoverErase as E
import Wall1.CompositionSyntax as O
import Wall1.TransportJoin as J
import Wall1.TransportCongruence as G
import Wall1.SpecializeDiamond as B
open import Wall1.ConsumerReplay using (Normal; stays)

-- Reifying S changes the arity check only. Its backend type is the
-- same dependent product as that of the contextual declaration.
reified : Slot → Nat
reified P = 1
reified _ = 0

Tm = KTm Slot
private variable
  i : Theory
  r t : Tm

dec : ∀ j → Dec S j
dec S = hit refl
dec P = miss (λ ())
dec v = miss (λ ())
dec w = miss (λ ())
dec z = miss (λ ())
dec b = miss (λ ())

test : Tm → Sub Slot Slot
test r S = code P r
test r j = k-var j

fixed : ∀ r j → (j ≡ S → Empty) → test r j ≡ k-var j
fixed r S h with h refl
... | ()
fixed r P h = refl
fixed r v h = refl
fixed r w h = refl
fixed r z h = refl
fixed r b h = refl

module Test (i : Theory) (r : Tm) = Row i reified S P refl refl r (test r) refl (fixed r) dec

formed : Strict L base (k-sort 0)
formed = D.app (ref P) (D.point B.same) B.same

code-ok : Strict L r k-unit-ty → Strict L (code P r) selector
code-ok h = D.lam formed (D.lam (D.wk formed)
  (C-ok (D.wk (D.wk formed)) (D.wk (D.wk h))
    (D.wk (D.var B.same B.same)) (D.var B.same B.same)) B.same) B.same

typed : Strict L r k-unit-ty → Typed L L (test r)
typed d {P} refl = ref P
typed d {v} refl = ref v
typed d {w} refl = ref w
typed d {S} refl = code-ok d
typed d {z} refl = ref z
typed d {b} refl = ref b

-- No index hypothesis at stock conversion. Under the constructor
-- comparison it suffices that the index cannot reach the point.
stock-reflect : ∀ r → Presented stock reified (subst (test r) t) → Presented stock reified t
stock-reflect r = Test.reflect stock r (λ ())

fresh-reflect : Presented i reified (subst (test (k-var z)) t) → Presented i reified t
fresh-reflect {i} = Test.reflect i (k-var z) avoid
  where
  avoid : Avoids i (k-var z)
  avoid _ (K.more () _)
