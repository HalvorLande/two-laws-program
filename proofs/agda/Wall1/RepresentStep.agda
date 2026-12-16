{-# OPTIONS --safe --without-K #-}

module Wall1.RepresentStep where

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
import Wall1.RepresentSub as S
open import Wall1.FunIndexBackend using (C)

-- The argument derivation may have made different choices under
-- the two motives and at the repeated index. Recover witnesses at
-- the inner annotation and the two data slots. Uniqueness compares
-- the given argument with the resulting uniform presentation.
literal : Erase r i → Erase (C A r x y) a →
          Σ _ λ b → Erase x b × Q.Result i a b
literal p h@(app (app _ q) (app (app (app _ (lam l _)) _) k)) =
  _ , q , Q.coded (functional h (S.code l p q k))

-- Simulation of a genuine extended step. The old comparison on
-- the right may need both directions even for a single step.
follow : Erase t a → Step t u → Σ _ λ b → Erase u b × (a ≈ b)
follow (app (lam p q) h) beta =
  _ , S.plug (S.single h) q , J.forward (K.more K.beta K.done)
follow (first (pair _ p _)) fstβ = _ , p , J.forward (K.more K.fstβ K.done)
follow (second (pair _ _ p)) sndβ = _ , p , J.forward (K.more K.sndβ K.done)
follow (app (app (app (global _) _) h) point) compute =
  _ , h , J.forward (K.more (K.compute refl) K.done)
follow (app (app (global ()) _) _) reset
follow (app (app (global ()) _) _) read
follow (project point q _ e) reset = _ , q , Q.functional e (Q.direct J.same J.same)
follow (project p q _ e) read with literal p q
... | _ , h , g = _ , h , Q.functional e g
follow (project _ _ _ _) (ap₁ (ap₁ ()))
follow (project p q h e) (ap₁ (ap₂ s)) with follow p s
... | _ , l , k = _ , project l q h (Q.transport k J.same J.same e) , J.same
follow (project p q h e) (ap₂ s) with follow q s
... | _ , l , k = _ , project p l h (Q.transport J.same k J.same e) , J.same
follow (app p q) (ap₁ s) with follow p s
... | _ , l , k = _ , app l q , G.respect K.ap₁ k
follow (app p q) (ap₂ s) with follow q s
... | _ , l , k = _ , app p l , G.respect K.ap₂ k
follow (lam p q) (lam₁ s) with follow p s
... | _ , l , k = _ , lam l q , G.respect K.lam₁ k
follow (lam p q) (lam₂ s) with follow q s
... | _ , l , k = _ , lam p l , G.respect K.lam₂ k
follow (pi p q) (pi₁ s) with follow p s
... | _ , l , k = _ , pi l q , G.respect K.pi₁ k
follow (pi p q) (pi₂ s) with follow q s
... | _ , l , k = _ , pi p l , G.respect K.pi₂ k
follow (sig p q) (sum₁ s) with follow p s
... | _ , l , k = _ , sig l q , G.respect K.sum₁ k
follow (sig p q) (sum₂ s) with follow q s
... | _ , l , k = _ , sig p l , G.respect K.sum₂ k
follow (pair p q h) (pair₀ s) with follow p s
... | _ , l , k = _ , pair l q h , G.respect K.pair₀ k
follow (pair p q h) (pair₁ s) with follow q s
... | _ , l , k = _ , pair p l h , G.respect K.pair₁ k
follow (pair p q h) (pair₂ s) with follow h s
... | _ , l , k = _ , pair p q l , G.respect K.pair₂ k
follow (first p) (pr₁ s) with follow p s
... | _ , l , k = _ , first l , G.respect K.pr₁ k
follow (second p) (pr₂ s) with follow p s
... | _ , l , k = _ , second l , G.respect K.pr₂ k

follow* : Erase t a → Steps t u → Σ _ λ b → Erase u b × (a ≈ b)
follow* h done = _ , h , J.same
follow* h (more p ps) with follow h p
... | _ , k , e with follow* k ps
... | _ , l , d = _ , l , J.via e d
