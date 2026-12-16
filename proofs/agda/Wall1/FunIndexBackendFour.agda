{-# OPTIONS --safe --without-K #-}

module Wall1.FunIndexBackendFour where

-- Distinguish the public grammar with the original four grants from
-- the larger grammar with object functions. The argument works under
-- raw conversion, without any normalization or typing hypothesis.
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import LawV2.GenericSubstitutionNaturality
open import Wall1.ReflectBackend using (_×_)
open import Wall1.ReflectFixed using (Public; name; feed; motive; star)
open import Wall1.FunIndexBackend
import Wall1.ConsumerSyntax as K
import Wall1.SpecializeDiamond as S
import Wall1.TransportJoin as J
open K using (Step; Steps; stock; plus-compute; done; more; ap₁; ap₂; Empty)

private variable
  V : Set
  α : V → Nat
  n : Nat
  i : K.Theory
  A x y z u v : KTm V

-- The only extra step allowed by plus-compute discards a complete
-- Unit call and keeps its complete method. Internal arities persist.
keep : Public α n u → Step i u v → Public α n v
keep (motive p) (ap₁ ())
keep (motive p) (ap₂ (K.lam₁ ()))
keep (motive p) (ap₂ (K.lam₂ s)) = motive (keep p s)
keep (feed f a) (ap₁ s) = feed (keep f s) a
keep (feed f a) (ap₂ s) = feed f (keep a s)
keep (feed () _) K.beta
keep (feed (feed (motive _) a) _) (K.compute _) = a
keep (feed (feed (feed () _) _) _) (K.compute _)

preserve : Public α n u → Steps i u v → Public α n v
preserve p done = p
preserve p (more s ss) = preserve (keep p s) ss

-- The reduced call still takes a fourth argument unless the index
-- reached the point. This is an exact syntactic obstruction.
private
  read-four : Read i z y u → Public α 0 u → (i ≡ plus-compute) × Steps i z k-unit
  read-four (open-d p q) (feed (feed (feed (feed () _) _) _) _)
  read-four (fired e p) _ = e , p
  read-four (erased e p) _ = e , p

  pick-four : Pick i z x y u → Public α 0 u → (i ≡ plus-compute) × Steps i z k-unit
  pick-four (hold _ h) (feed _ a) = read-four h a
  pick-four (gone e h) _ = e , h

-- No substitution into the displayed calls can make them presentable
-- at stock conversion. Even a literal point index fails this test.
d-out : Public α 0 u → d A z y S.≈ u → Empty
d-out h (S.meet _ p q) with read-four (view-d (S.to-stock p)) (preserve h (S.to-stock q))
... | () , _

C-out : Public α 0 u → C A z x y S.≈ u → Empty
C-out h (S.meet _ p q) with pick-four (view-C (S.to-stock p)) (preserve h (S.to-stock q))
... | () , _

-- Allow the constructor computation everywhere. Representatives are
-- exactly characterized, including ones reached via arbitrary detours.
Four : (V → Nat) → KTm V → Set
Four {V} α t = Σ (KTm V) (λ u → Public α 0 u × (t J.≈ u))

d-requires : Four α (d A z y) → z J.≈ k-unit
d-requires (_ , h , J.join _ p q) with read-four (view-d p) (preserve h q)
... | _ , s = J.forward s

d-gives : z J.≈ k-unit → Four α (d A z y)
d-gives h = _ , star , d-point h

C-requires : Four α (C A z x y) → (z J.≈ k-unit) × Four α x
C-requires (_ , h , J.join _ p q) with pick-four (view-C p) (preserve h q)
... | _ , s = J.forward s , _ , h , J.via (J.back (C-point (J.forward s))) (J.join _ p q)

C-gives : (z J.≈ k-unit) × Four α x → Four α (C A z x y)
C-gives (e , _ , p , q) = _ , p , J.via (C-point e) q
