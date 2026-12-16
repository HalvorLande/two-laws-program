{-# OPTIONS --safe --without-K #-}

module Wall1.RepresentObservation where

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

open import LawV2.SelfContainmentGenerativity using (_⊎_; inl; inr)
import Wall1.RepresentClients as C
import Wall1.RepresentProbe as T
import Wall1.RepresentDomain as H
import Wall1.RepresentSound as D
import Wall1.RepresentDependent as L
import Wall1.FunIndexClosedSyntax as F
import Wall1.RepresentDependentMaps as M

-- Explicit parameters are fixed names in the result context.
-- Without them a common permutation of names need not be observable.
frame : Sub V W → Sub (V ⊎ W) W
frame σ (inl i) = σ i
frame σ (inr j) = k-var j

parameters : ∀ {σ τ : Sub V W} → C.Equal σ τ → C.Equal (frame σ) (frame τ)
parameters (C.equal p q e) =
  C.equal (λ { (inl i) → p i ; (inr j) → _ , var })
          (λ { (inl i) → q i ; (inr j) → _ , var })
          (λ { (inl i) → e i ; (inr j) → same })

-- Observe just existence. The client seeing σ must be certified.
-- On τ even a single execution to ANY old expression suffices.
Pass : Sub V W → Sub V W → Set
Pass {V} {W} σ τ = ∀ (t : KTm (V ⊎ W)) →
  Certified (subst (frame σ) t) → H.Returns (subst (frame τ) t)

sufficient : ∀ {σ τ : Sub V W} → C.Equal σ τ → Pass σ τ
sufficient h t p = H.returns (snd (fst (C.sufficient (parameters h) t p)))

private
  -- Embed a particular parameter expression, leaving every slot
  -- free for substitution. Even a new test can use this expression.
  fixed : (σ : Sub V W) (t : KTm W) → subst (frame σ) (rename inr t) ≡ t
  fixed σ t = trans (subst-rename-fusion (frame σ) inr t) (subst-id t)

  probe : V → KTm W → KTm (V ⊎ W)
  probe i t = T.test k-unit-ty (k-var (inl i)) (rename inr t)

  run : (σ : Sub V W) (i : V) (t : KTm W) →
        subst (frame σ) (probe i t) ≡ T.test k-unit-ty (σ i) t
  run σ i t rewrite T.natural (frame σ) k-unit-ty (k-var (inl i)) (rename inr t)
                  | fixed σ t = refl

  -- The comparison parameter can be chosen OLD. A certificate
  -- suffices to construct it, with no normalization search.
  self : (σ : Sub V W) (i : V) {a : KTm W} → Erase (σ i) a →
         Certified (subst (frame σ) (probe i a))
  self σ i {a} p rewrite run σ i a =
    _ , T.certify unit p (identity (old p)) (D.realize p)

  detect : (τ : Sub V W) (i : V) (a : KTm W) →
           H.Returns (subst (frame τ) (probe i a)) → Join (τ i) a
  detect τ i a h rewrite run τ i a = T.detect h

necessary : ∀ {σ τ : Sub V W} → (∀ i → Certified (σ i)) → (∀ i → Certified (τ i)) →
            Pass σ τ → C.Equal σ τ
necessary {σ = σ} {τ} h k f = C.equal h k meets
  where
  meets : ∀ i → Join (σ i) (τ i)
  meets i with h i | k i
  ... | a , p | _ , q =
    D.agree p q (J.back (D.reflect q (identity (old p))
      (detect τ i a (f (probe i a) (self σ i p)))))

-- A representative also transports dependent judgments of
-- instances. The raw template may be uncertified in isolation.
form : ∀ {σ τ : Sub V W} {Γ : F.Context W} (A : KTm V) →
       C.Equal σ τ → L.Form Γ (subst σ A) → L.Form Γ (subst τ A)
form A h (L.form p d) with C.transfer (C.client h A) p
... | _ , q , e = L.form q (F.conv d e)

program : ∀ {σ τ : Sub V W} {Γ : F.Context W} (t A : KTm V) →
          C.Equal σ τ → L.Der Γ (subst σ t) (subst σ A) → L.Der Γ (subst τ t) (subst τ A)
program t A h (L.der p q d) with C.transfer (C.client h t) p | C.transfer (C.client h A) q
... | _ , l , e | _ , r , f = L.der l r (F.conv (F.term d e) f)

assignment : ∀ {σ τ : Sub V W} {Γ : F.Context V} {Δ : F.Context W} →
             C.Equal σ τ → L.Maps Γ Δ σ → L.Maps Γ Δ τ
assignment (C.equal p q h) (L.maps l m) =
  L.maps (λ i → snd (q i)) (M.congr m (λ i → D.reflect (l i) (snd (q i)) (h i)))
