{-# OPTIONS --safe --without-K #-}

module Wall1.FunIndexPull where

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import LawV2.GenericSubstitutionNaturality
open import Wall1.ReflectFixed using (extend)
open import Wall1.CompositionSyntax using (here; up)
import Wall1.ConsumerSyntax as K
open K using (Step; Steps; use; Empty; Theory; stock; plus-compute)

import Wall1.CompositionSyntax as D
import Wall1.SpecializeDiamond as S
private variable
  V W : Set
  a b t u : KTm V
  α δ : V → Nat
  n : Nat
  i : Theory

-- A reduction under a still-pending argument can be replayed
-- before we weakened the supplied argument to go under its binder.
private
  beta : ∀ (r : V → W) (x : KTm V) y → rename r (subst (K.one x) y) ≡
         subst (K.one (rename r x)) (rename (lift-ren r) y)
  beta r x y = trans (cong (rename r) (sym (S.bridge y x)))
    (trans (D.cut-rename r x y) (S.bridge (rename (lift-ren r) y) (rename r x)))

pull : ∀ {v e : KTm W} (r : V → W) (t : KTm V) → Step i e v → rename r t ≡ e →
       Σ (KTm V) λ u → Σ (Step i t u) λ _ → rename r u ≡ v
pull r (k-pi a b) (K.pi₁ s) refl with pull r a s refl
... | _ , p , refl = _ , K.pi₁ p , refl
pull r (k-pi a b) (K.pi₂ s) refl with pull (lift-ren r) b s refl
... | _ , p , refl = _ , K.pi₂ p , refl
pull r (k-lam a b) (K.lam₁ s) refl with pull r a s refl
... | _ , p , refl = _ , K.lam₁ p , refl
pull r (k-lam a b) (K.lam₂ s) refl with pull (lift-ren r) b s refl
... | _ , p , refl = _ , K.lam₂ p , refl
pull r (k-sigma a b) (K.sum₁ s) refl with pull r a s refl
... | _ , p , refl = _ , K.sum₁ p , refl
pull r (k-sigma a b) (K.sum₂ s) refl with pull (lift-ren r) b s refl
... | _ , p , refl = _ , K.sum₂ p , refl
pull r (k-pair a b c) (K.pair₀ s) refl with pull r a s refl
... | _ , p , refl = _ , K.pair₀ p , refl
pull r (k-pair a b c) (K.pair₁ s) refl with pull r b s refl
... | _ , p , refl = _ , K.pair₁ p , refl
pull r (k-pair a b c) (K.pair₂ s) refl with pull r c s refl
... | _ , p , refl = _ , K.pair₂ p , refl
pull r (k-fst a) (K.pr₁ s) refl with pull r a s refl
... | _ , p , refl = _ , K.pr₁ p , refl
pull r (k-snd a) (K.pr₂ s) refl with pull r a s refl
... | _ , p , refl = _ , K.pr₂ p , refl
pull r (k-app a b) (K.ap₁ s) refl with pull r a s refl
... | _ , p , refl = _ , K.ap₁ p , refl
pull r (k-app a b) (K.ap₂ s) refl with pull r b s refl
... | _ , p , refl = _ , K.ap₂ p , refl
pull r (k-fst (k-pair _ _ _)) K.fstβ refl = _ , K.fstβ , refl
pull r (k-snd (k-pair _ _ _)) K.sndβ refl = _ , K.sndβ , refl
pull r (k-app (k-lam _ y) x) K.beta refl = _ , K.beta , beta r x y
pull r (k-app (k-app (k-app (k-global 0) _) _) k-unit) (K.compute e) refl = _ , K.compute e , refl
