{-# OPTIONS --safe --without-K #-}

module Wall1.RepresentSub where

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

open import Wall1.ProjectSub using (rename-as)
open import Wall1.FunIndexBackend using (C)
import Wall1.FunIndexBackendClients as H

private
  reindex : (ρ : V → W) {i a b : KTm V} →
            Q.Result i a b → Q.Result (rename ρ i) (rename ρ a) (rename ρ b)
  reindex ρ {i} {a} {b} p rewrite rename-as ρ i | rename-as ρ a | rename-as ρ b =
    Q.specialize (k-var ∘ ρ) p

raising : (ρ : V → W) {t a : KTm V} → Erase t a → Erase (rename ρ t) (rename ρ a)
raising ρ var = var
raising ρ sort = sort
raising ρ point = point
raising ρ unit = unit
raising ρ (global {n} h) = global (O.weaken ρ (k-global n) h)
raising ρ (pi p q) = pi (raising ρ p) (raising (lift-ren ρ) q)
raising ρ (sig p q) = sig (raising ρ p) (raising (lift-ren ρ) q)
raising ρ (lam p q) = lam (raising ρ p) (raising (lift-ren ρ) q)
raising ρ (app p q) = app (raising ρ p) (raising ρ q)
raising ρ (pair p q h) = pair (raising ρ p) (raising ρ q) (raising ρ h)
raising ρ (first p) = first (raising ρ p)
raising ρ (second p) = second (raising ρ p)
raising ρ (project {b = b} p q h e) =
  project (raising ρ p) (raising ρ q) (O.weaken ρ b h) (reindex ρ e)

Maps : Sub V W → Sub V W → Set
Maps σ τ = ∀ i → Erase (σ i) (τ i)

lift : ∀ {σ τ : Sub V W} → Maps σ τ → Maps (lift-sub σ) (lift-sub τ)
lift h bound = var
lift h (free i) = raising free (h i)

-- The two assignments may differ at every slot. At a projection
-- only the OLD assignment is used to specialize the old graph.
plug : ∀ {σ τ : Sub V W} {t a : KTm V} →
       Maps σ τ → Erase t a → Erase (subst σ t) (subst τ a)
plug h (var {i}) = h i
plug h sort = sort
plug h point = point
plug h unit = unit
plug {τ = τ} h (global {n} p) = global (O.sub τ (λ i → old (h i)) (k-global n) p)
plug h (pi p q) = pi (plug h p) (plug (lift h) q)
plug h (sig p q) = sig (plug h p) (plug (lift h) q)
plug h (lam p q) = lam (plug h p) (plug (lift h) q)
plug h (app p q) = app (plug h p) (plug h q)
plug h (pair p q s) = pair (plug h p) (plug h q) (plug h s)
plug h (first p) = first (plug h p)
plug h (second p) = second (plug h p)
plug {τ = τ} h (project {b = b} p q s e) =
  project (plug h p) (plug h q) (O.sub τ (λ i → old (h i)) b s) (Q.specialize τ e)

single : Erase t a → Maps (K.one t) (K.one a)
single p bound = p
single p (free i) = var

compose : ∀ {σ τ : Sub V W} {ρ δ : Sub W Z} →
          Maps ρ δ → Maps σ τ → Maps (ρ ∘s σ) (δ ∘s τ)
compose h k i = plug h (k i)

choices : ∀ {σ τ δ : Sub V W} → Maps σ τ → Maps σ δ → H.Agree τ δ
choices h k i = functional (h i) (k i)

-- A canonical erasure of a literal code. Other erasures may have
-- evaluated its three carrier occurrences quite differently.
code : Erase A B → Erase r s → Erase x a → Erase y b →
       Erase (C A r x y) (C B s a b)
code p i h k =
  app (app (app (global tt) (lam unit (raising free p))) h)
    (app (app (app (app (global tt) (lam unit (pi (raising free p) unit)))
      (lam p point)) i) k)

reader : Erase A B → Erase r s → Erase x a → Erase y b →
         Erase (R r (C A r x y)) a
reader p i h k = project i (code p i h k) (old h) (Q.coded J.same)

at-point : Erase t a → Erase (R k-unit t) a
at-point h = project point h (old h) (Q.direct J.same J.same)
