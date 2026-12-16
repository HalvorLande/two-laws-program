{-# OPTIONS --safe --without-K #-}

-- Local beta, dependent products and simultaneous substitution into
-- the four-grant compiler. The laws hold even for nonlinear motives.
module Wall1.ReflectFusion where

open import Wall1.ReflectSyntax
open import Wall1.TransportAnchor using (pi; sigma; pair; lam; app; fst; snd)
import LawV2.GenericSubstitutionNaturality as G
import Wall1.CompositionSyntax as C
import Wall1.ConsumerSyntax as K
import Wall1.ReturnSyntax as R

private variable V W : Set

record Matches (σ : Sub V W) (γ : Env V) (δ : Env W) : Set where
  constructor both
  field
    heads : ∀ i → subst σ (head γ i) ≡ head δ i
    args : ∀ i → subst σ (arg γ i) ≡ arg δ i
open Matches public

lift-match : ∀ {σ : Sub V W} {γ δ} → Matches σ γ δ →
             Matches (lift-sub σ) (bind γ) (bind δ)
lift-match {σ = σ} {γ} (both h a) = both
  (λ i → trans (C.under σ (head γ i)) (cong C.up (h i)))
  (λ { zero → refl ; (suc i) → trans (C.under σ (arg γ i)) (cong C.up (a i)) })

mutual
  fuse : ∀ {σ : Sub V W} {γ δ} → Matches σ γ δ → ∀ e → subst σ (emit γ e) ≡ emit δ e
  fuse h (local i) = args h i
  fuse h (meta i as) = fused h (heads h i) as
  fuse h (elim A b t) = cong₃ K.use
    (cong (k-lam k-unit-ty) (fuse (lift-match h) A)) (fuse h b) (fuse h t)
  fuse h unit-type = refl
  fuse h point = refl
  fuse h (sort _) = refl
  fuse h (pi _ _) = refl
  fuse h (lam _ _) = refl
  fuse h (app _ _) = refl
  fuse h (sigma _ _) = refl
  fuse h (pair _ _ _) = refl
  fuse h (fst _) = refl
  fuse h (snd _) = refl

  fused : ∀ {σ : Sub V W} {γ δ f g} → Matches σ γ δ → subst σ f ≡ g →
          ∀ as → subst σ (feed γ f as) ≡ feed δ g as
  fused h u [] = u
  fused h u (a ∷ as) = fused h (cong₂ k-app u (fuse h a)) as

row-fuse : ∀ {σ : Sub V W} {γ δ} → Matches σ γ δ → ∀ As B →
           subst σ (row γ As B) ≡ row δ As B
row-fuse h [] B = fuse h B
row-fuse h (A ∷ As) B = cong₂ k-pi (fuse h A) (row-fuse (lift-match h) As B)

ext : ∀ {γ δ : Env V} → (∀ i → head γ i ≡ head δ i) →
      (∀ i → arg γ i ≡ arg δ i) → ∀ e → emit γ e ≡ emit δ e
ext {γ = γ} h a e = trans (sym (G.subst-id (emit γ e)))
  (fuse (both (λ i → trans (G.subst-id _) (h i))
              (λ i → trans (G.subst-id _) (a i))) e)

binder : (F : Frame V) → ∀ e → emit (bind (view F)) e ≡ code (fresh F) e
binder F = ext (λ _ → refl) (λ { zero → refl ; (suc _) → refl })

-- Cutting the first binder of a compiled telescope accumulates an
-- argument in its local environment. The remaining binders are live.
cut-match : ∀ (γ : Env V) x → Matches (C.one x) (bind γ) (enter γ x)
cut-match γ x = both (λ i → C.drop x _) (λ { zero → refl ; (suc i) → C.drop x _ })

cut-row : ∀ (γ : Env V) x As B →
          C.cut x (row (bind γ) As B) ≡ row (enter γ x) As B
cut-row γ x = row-fuse (cut-match γ x)

mutual
  renamed : ∀ (γ δ : Env V) r → (∀ i → head γ i ≡ head δ i) →
    (∀ i → arg γ (r i) ≡ arg δ i) → ∀ e → emit γ (ren r e) ≡ emit δ e
  renamed γ δ r h a (local i) = a i
  renamed γ δ r h a (meta i as) = ren-list γ δ r h a _ as (h i)
  renamed γ δ r h a (elim A b t) = cong₃ K.use
    (cong (k-lam k-unit-ty) (renamed (bind γ) (bind δ) (R.lift r)
      (λ i → cong C.up (h i)) (λ { zero → refl ; (suc i) → cong C.up (a i) }) A))
    (renamed γ δ r h a b) (renamed γ δ r h a t)
  renamed γ δ r h a unit-type = refl
  renamed γ δ r h a point = refl
  renamed γ δ r h a (sort _) = refl
  renamed γ δ r h a (pi _ _) = refl
  renamed γ δ r h a (lam _ _) = refl
  renamed γ δ r h a (app _ _) = refl
  renamed γ δ r h a (sigma _ _) = refl
  renamed γ δ r h a (pair _ _ _) = refl
  renamed γ δ r h a (fst _) = refl
  renamed γ δ r h a (snd _) = refl

  ren-list : ∀ (γ δ : Env V) r → (∀ i → head γ i ≡ head δ i) →
    (∀ i → arg γ (r i) ≡ arg δ i) → ∀ f as {g} → f ≡ g →
    feed γ f (R.renames r as) ≡ feed δ g as
  ren-list γ δ r h a f [] u = u
  ren-list γ δ r h a f (x ∷ xs) u = ren-list γ δ r h a _ xs
    (cong₂ k-app u (renamed γ δ r h a x))

lift-up : (γ : Env V) → Env (Lift V)
lift-up γ = env (C.up ∘ head γ) (C.up ∘ arg γ)

up-match : (γ : Env V) → Matches (k-var ∘ free) γ (lift-up γ)
up-match γ = both (λ i → sym (G.rename-as-subst free _)) (λ i → sym (G.rename-as-subst free _))

weak : ∀ (γ : Env V) e → emit (bind γ) (ren suc e) ≡ C.up (emit γ e)
weak γ e = trans (renamed (bind γ) (lift-up γ) suc (λ _ → refl) (λ _ → refl) e)
  (trans (sym (fuse (up-match γ) e)) (sym (G.rename-as-subst free _)))

mutual
  local-law : ∀ (γ δ : Env V) ρ → (∀ i → head γ i ≡ head δ i) →
    (∀ i → emit γ (ρ i) ≡ arg δ i) → ∀ e → emit γ (plug ρ e) ≡ emit δ e
  local-law γ δ ρ h a (local i) = a i
  local-law γ δ ρ h a (meta i as) = local-list γ δ ρ h a _ as (h i)
  local-law γ δ ρ h a (elim A b t) = cong₃ K.use
    (cong (k-lam k-unit-ty) (local-law (bind γ) (bind δ) (raise-images ρ)
      (λ i → cong C.up (h i))
      (λ { zero → refl ; (suc i) → trans (weak γ (ρ i)) (cong C.up (a i)) }) A))
    (local-law γ δ ρ h a b) (local-law γ δ ρ h a t)
  local-law γ δ ρ h a unit-type = refl
  local-law γ δ ρ h a point = refl
  local-law γ δ ρ h a (sort _) = refl
  local-law γ δ ρ h a (pi _ _) = refl
  local-law γ δ ρ h a (lam _ _) = refl
  local-law γ δ ρ h a (app _ _) = refl
  local-law γ δ ρ h a (sigma _ _) = refl
  local-law γ δ ρ h a (pair _ _ _) = refl
  local-law γ δ ρ h a (fst _) = refl
  local-law γ δ ρ h a (snd _) = refl

  local-list : ∀ (γ δ : Env V) ρ → (∀ i → head γ i ≡ head δ i) →
    (∀ i → emit γ (ρ i) ≡ arg δ i) → ∀ f as {g} → f ≡ g →
    feed γ f (plugs ρ as) ≡ feed δ g as
  local-list γ δ ρ h a f [] u = u
  local-list γ δ ρ h a f (x ∷ xs) u = local-list γ δ ρ h a _ xs
    (cong₂ k-app u (local-law γ δ ρ h a x))

at : ∀ (γ : Env V) e x →
  C.cut (emit γ x) (emit (bind γ) e) ≡ emit γ (inst e x)
at γ e x = trans (fuse (cut-match γ (emit γ x)) e)
  (sym (local-law γ (enter γ (emit γ x)) (push x local)
       (λ _ → refl) (λ { zero → refl ; (suc _) → refl }) e))
