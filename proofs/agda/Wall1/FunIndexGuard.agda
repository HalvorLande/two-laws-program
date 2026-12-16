{-# OPTIONS --safe --without-K #-}

module Wall1.FunIndexGuard where

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import LawV2.GenericSubstitutionNaturality
open import Wall1.ReflectFixed using (extend)
open import Wall1.CompositionSyntax using (here; up)
import Wall1.ConsumerSyntax as K
open K using (Step; Steps; use; Empty; Theory; stock; plus-compute)

import Wall1.TransportCongruence as G
import Wall1.TransportJoin as J
import Wall1.SpecializeDiamond as S
open import Wall1.FunIndexPublic using (Public; Presented; reduce)

private variable
  V W : Set
  a b t u : KTm V
  α δ : V → Nat
  n : Nat
  i : Theory

private variable
  Z : Set
  j : Z → V
  k : Z → W

append : Steps i a b → Steps i b t → Steps i a t
append K.done h = h
append (K.more s r) h = K.more s (append r h)

inside : {f : KTm V → KTm W} →
  (∀ {a b} → Step i a b → Step i (f a) (f b)) →
  ∀ {a b} → Steps i a b → Steps i (f a) (f b)
inside h K.done = K.done
inside h (K.more s r) = K.more (h s) (inside h r)

move : (σ : Sub V W) → Steps i a b → Steps i (subst σ a) (subst σ b)
move {i = stock} σ h = S.to-stock (S.under (S.plug (λ x → S.stay (σ x))) (S.from-stock h))
move {i = plus-compute} σ h = J.series (G.along σ (J.parallel h))

follow : Steps i a b → Presented i α a → Presented i α b
follow {i = stock} p (_ , q , h) with S.confluent (S.from-stock p) (S.from-stock q)
... | S.meet _ s t = _ , S.to-stock s , reduce h (S.to-stock t)
follow {i = plus-compute} p (_ , q , h) with J.church-rosser p q
... | J.join _ s t = _ , s , reduce h t

-- A permanent name can be weakened under new binders. To test the
-- index discharge all the local variables, fixing those names.
higher : (Z → V) → Z → Lift V
higher j x = free (j x)

Section : (Z → V) → Sub V Z → Set
Section j τ = ∀ x → τ (j x) ≡ k-var x

record Split {Z V : Set} (j : Z → V) : Set where
  constructor split
  field
    send : Sub V Z
    law : Section j send
open Split

above : Split j → Split (higher j)
send (above h) bound = k-unit
send (above h) (free x) = send h x
law (above h) = law h

Avoids : Theory → KTm V → Set
Avoids i z = i ≡ plus-compute → Steps i z k-unit → Empty

Guard : Theory → (Z → V) → KTm V → Set
Guard {Z} {V} i j z = ∀ τ → Section j τ → Avoids i (subst τ z)

original : Avoids i a → Guard i (λ x → x) a
original {a = a} h τ q rewrite subst-cong {σ₁ = τ} {σ₂ = id-sub} q a | subst-id a = h

safe : Split j → Guard i j a → Avoids i a
safe s h e r = h (send s) (law s) e (move (send s) r)

step : Guard i j a → Step i a b → Guard i j b
step h r τ p e q = h τ p e (append (move τ (K.more r K.done)) q)

along : ∀ (σ : Sub V W) → (∀ x → σ (j x) ≡ k-var (k x)) →
        Guard i j a → Guard i k (subst σ a)
along {j = j} {a = a} σ h g τ p rewrite subst-comp τ σ a =
  g (τ ∘s σ) (λ x → trans (cong (subst τ) (h x)) (p x))

weaken : ∀ (r : V → W) → (∀ x → r (j x) ≡ k x) → Guard i j a → Guard i k (rename r a)
weaken {a = a} r h g τ p rewrite subst-rename-fusion τ r a =
  g (τ ∘ r) (λ x → trans (cong τ (h x)) (p x))
