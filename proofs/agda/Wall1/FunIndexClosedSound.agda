{-# OPTIONS --safe --without-K #-}

module Wall1.FunIndexClosedSound where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import LawV2.GenericSubstitutionNaturality
open import Wall1.TransportJoin using (_≈_; same; back; via; stock)
open import Wall1.TransportCongruence using (apps; move; by-eq)
open import Wall1.FunIndexClosedHead using (plug)
open import Wall1.FunIndexClosedSyntax
open import Wall1.FunIndexClosedRelation using (Name; atom; P; module At)
import Wall1.CompositionSyntax as C

module Interpret (I : Set) where
  module R = At I
  open R using (Small; Elem; Index; Payload; change; view; convert; retype)
  private variable
    V W : Set
    Γ : Context V
    Δ : Context W
    σ : Sub V (Name I)
    τ : Sub W V
    A t : KTm V

  record Env {V : Set} (Γ : Context V) (σ : Sub V (Name I)) : Set₁ where
    constructor env
    field
      fam : ∀ i → Elem i k-unit-ty → Small (k-app (subst σ (family Γ)) i)
      val : ∀ {x A} → slot Γ x A → Elem (σ x) (subst σ A)
  open Env

  private
    extend : Sub V (Name I) → R.Tm → Sub (Lift V) (Name I)
    extend σ a = C.one a ∘s lift-sub σ

    body : ∀ (σ : Sub V (Name I)) a D →
           subst (extend σ a) D ≡ C.cut a (subst (lift-sub σ) D)
    body σ a D = sym (subst-comp (C.one a) (lift-sub σ) D)

    drop : ∀ (σ : Sub V (Name I)) a D → subst (extend σ a) (C.up D) ≡ subst σ D
    drop σ a D rewrite body σ a (C.up D) | C.under σ D = C.drop _ _

    cast : ∀ {A B} → A ≈ B → Small A → Small B
    cast p (X , r) = X , retype p r

    extend-env : Env Γ σ → ∀ {a} → Elem a (subst σ A) → Env (Γ ▻ A) (extend σ a)
    extend-env {Γ = Γ} {σ = σ} {A = A} h {a} x = env f g
      where
      f : ∀ i → Elem i k-unit-ty → Small (k-app (subst (extend σ a) (C.up (family Γ))) i)
      f i u = cast (apps (by-eq (sym (drop σ a (family Γ)))) same) (fam h i u)
      g : ∀ {j B} → slot (Γ ▻ A) j B → Elem (extend σ a j) (subst (extend σ a) B)
      g {bound} p = change (via (by-eq (sym (drop σ a A))) (move (extend σ a) (stock p))) x
      g {free i} (B , q , p) = convert (by-eq (sym (C.drop a (σ i))))
        (change (via (by-eq (sym (drop σ a B))) (move (extend σ a) (stock p))) (val h q))

  mutual
    formation : Form Γ A → Env Γ σ → Small (subst σ A)
    formation unit h = Index , R.unit same
    formation (at d) h = fam h _ (sound d h)
    formation {σ = σ} (pi {D = D} a b) h = R.form-pi (formation a h) λ v x →
      cast (by-eq (body σ v D)) (formation b (extend-env h x))
    formation {σ = σ} (sig {D = D} a b) h = R.form-sig (formation a h) λ v x →
      cast (by-eq (body σ v D)) (formation b (extend-env h x))
    formation {σ = σ} (conv a e) h = cast (move σ e) (formation a h)
    formation (use a d) h = cast (apps same (back (view (R.unit same) (sound d h)))) (formation a h)
    formation {σ = σ} (cut {σ = τ} {A} a m) h =
      cast (by-eq (sym (subst-comp σ τ A))) (formation a (map-env m h))

    sound : Der Γ t A → Env Γ σ → Elem (subst σ t) (subst σ A)
    sound (var d) h = val h d
    sound point h = Index , R.unit same , same
    sound {σ = σ} (lam {b = b} {D} a d) h = R.lam (formation a h) λ v x →
      convert (by-eq (body σ v b)) (change (by-eq (body σ v D)) (sound d (extend-env h x)))
    sound {σ = σ} (app {x = x} {D = D} f d) h =
      change (by-eq (sym (C.cut-subst σ x D))) (R.app (sound f h) (sound d h))
    sound {σ = σ} (pair {D = D} {x} b c d) h =
      R.intro (formation b h) (sound c h) (change (by-eq (C.cut-subst σ x D)) (sound d h))
    sound (first p) h = R.first (sound p h)
    sound {σ = σ} (second {x} {D = D} p) h =
      change (by-eq (sym (C.cut-subst σ (k-fst x) D))) (R.second (sound p h))
    sound {σ = σ} (use M a i) h = R.use (subst σ M) (sound a h) (sound i h)
    sound {σ = σ} (conv d p) h = change (move σ p) (sound d h)
    sound {σ = σ} (term d p) h = convert (move σ p) (sound d h)
    sound {σ = σ} (cut {σ = τ} {t} {A} d m) h =
      convert (by-eq (sym (subst-comp σ τ t)))
        (change (by-eq (sym (subst-comp σ τ A))) (sound d (map-env m h)))
    sound {σ = σ} (along D {i = i} {j} a b d) h =
      change (via (by-eq (C.cut-subst σ i D))
              (via (plug {D = subst (lift-sub σ) D} (via (view (R.unit same) (sound a h)) (back (view (R.unit same) (sound b h)))) same)
                   (by-eq (sym (C.cut-subst σ j D))))) (sound d h)

    map-env : Maps Δ Γ τ → Env Γ σ → Env Δ (σ ∘s τ)
    map-env {Δ = Δ} {τ = τ} {σ = σ} (assign d m) h = env f g
      where
      f : ∀ i → Elem i k-unit-ty → Small (k-app (subst (σ ∘s τ) (family Δ)) i)
      f i x = cast (apps (by-eq (trans (drop σ i (subst τ (family Δ))) (subst-comp σ τ (family Δ)))) same)
                   (formation d (extend-env h x))
      g : ∀ {j B} → slot Δ j B → Elem ((σ ∘s τ) j) (subst (σ ∘s τ) B)
      g {B = B} u = change (by-eq (subst-comp σ τ B)) (sound (m u) h)
