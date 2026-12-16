{-# OPTIONS --safe --without-K #-}

module Wall1.ProjectSub where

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

-- The repeated index and the repeated type are both replaced
-- simultaneously, even in the two motive bodies.
sub-β : ∀ (σ : Sub V W) (x : KTm V) b → subst σ (subst (K.one x) b) ≡
        subst (K.one (subst σ x)) (subst (lift-sub σ) b)
sub-β σ x b = trans (cong (subst σ) (sym (S.bridge b x)))
  (trans (D.cut-subst σ x b) (S.bridge (subst (lift-sub σ) b) (subst σ x)))

move : (σ : Sub V W) → Step a b → Step (subst σ a) (subst σ b)
move σ (beta {b = b} {a}) rewrite sub-β σ a b = beta
move σ fstβ = fstβ
move σ sndβ = sndβ
move σ compute = compute
move σ reset = reset
move σ (read {A} {r} {x} {y}) rewrite C-map σ A r x y = read
move σ (ap₁ s) = ap₁ (move σ s)
move σ (ap₂ s) = ap₂ (move σ s)
move σ (lam₁ s) = lam₁ (move σ s)
move σ (lam₂ s) = lam₂ (move (lift-sub σ) s)
move σ (pi₁ s) = pi₁ (move σ s)
move σ (pi₂ s) = pi₂ (move (lift-sub σ) s)
move σ (sum₁ s) = sum₁ (move σ s)
move σ (sum₂ s) = sum₂ (move (lift-sub σ) s)
move σ (pair₀ s) = pair₀ (move σ s)
move σ (pair₁ s) = pair₁ (move σ s)
move σ (pair₂ s) = pair₂ (move σ s)
move σ (pr₁ s) = pr₁ (move σ s)
move σ (pr₂ s) = pr₂ (move σ s)

along : (σ : Sub V W) → Steps a b → Steps (subst σ a) (subst σ b)
along σ = inside (move σ)

rename-as : (r : V → W) (t : KTm V) → rename r t ≡ subst (k-var ∘ r) t
rename-as r t = trans (cong (rename r) (sym (subst-id t))) (rename-subst-fusion r id-sub t)

ren : (r : V → W) → Step a b → Step (rename r a) (rename r b)
ren {a = a} {b} r s rewrite rename-as r a | rename-as r b = move (k-var ∘ r) s

record Split {V W : Set} (r : V → W) : Set where
  constructor inverse
  field
    down : Sub W V
    law : ∀ x → down (r x) ≡ k-var x

open Split

higher : ∀ {r : V → W} → Split r → Split (lift-ren r)
down (higher h) = lift-sub (down h)
law (higher h) bound = refl
law (higher h) (free x) = cong up (law h x)

lift : Split {V} free
lift = inverse (K.one k-unit) (λ _ → refl)

private
  cancel : ∀ {r : V → W} (h : Split r) a → subst (down h) (rename r a) ≡ a
  cancel {r = r} h a = trans (subst-rename-fusion (down h) r a)
    (trans (subst-cong (law h) a) (subst-id a))

  reflect : ∀ {r : V → W} (h : Split r) t → Step (rename r t) (rename r u) → Step t u
  reflect {u = u} {r = r} h t s with move (down h) s
  ... | p rewrite cancel h t | cancel h u = p

  -- A matching read redex retains the method at this fixed path.
  -- The rest of the pattern need not be reconstructed by hand.
  focus : ∀ {f g x b : KTm W} (ρ : V → W) → Split ρ → ∀ t →
          rename ρ t ≡ k-app f (k-app (k-app g x) b) → Step (k-app f (k-app (k-app g x) b)) x →
          Σ _ λ v → Σ (Step t v) (λ _ → rename ρ v ≡ x)
  focus ρ h (k-app f (k-app (k-app g x) t)) refl s = x , reflect h _ s , refl

  ren-β : ∀ (r : V → W) (x : KTm V) y → rename r (subst (K.one x) y) ≡
          subst (K.one (rename r x)) (rename (lift-ren r) y)
  ren-β r x y = trans (cong (rename r) (sym (S.bridge y x)))
    (trans (D.cut-rename r x y) (S.bridge (rename (lift-ren r) y) (rename r x)))

pull : ∀ {v e : KTm W} (r : V → W) → Split r → (t : KTm V) → Step e v → rename r t ≡ e →
       Σ (KTm V) λ u → Σ (Step t u) λ _ → rename r u ≡ v
pull r h (k-pi a b) (pi₁ s) refl with pull r h a s refl
... | _ , p , refl = _ , pi₁ p , refl
pull r h (k-pi a b) (pi₂ s) refl with pull (lift-ren r) (higher h) b s refl
... | _ , p , refl = _ , pi₂ p , refl
pull r h (k-lam a b) (lam₁ s) refl with pull r h a s refl
... | _ , p , refl = _ , lam₁ p , refl
pull r h (k-lam a b) (lam₂ s) refl with pull (lift-ren r) (higher h) b s refl
... | _ , p , refl = _ , lam₂ p , refl
pull r h (k-sigma a b) (sum₁ s) refl with pull r h a s refl
... | _ , p , refl = _ , sum₁ p , refl
pull r h (k-sigma a b) (sum₂ s) refl with pull (lift-ren r) (higher h) b s refl
... | _ , p , refl = _ , sum₂ p , refl
pull r h (k-pair a b c) (pair₀ s) refl with pull r h a s refl
... | _ , p , refl = _ , pair₀ p , refl
pull r h (k-pair a b c) (pair₁ s) refl with pull r h b s refl
... | _ , p , refl = _ , pair₁ p , refl
pull r h (k-pair a b c) (pair₂ s) refl with pull r h c s refl
... | _ , p , refl = _ , pair₂ p , refl
pull r h (k-fst a) (pr₁ s) refl with pull r h a s refl
... | _ , p , refl = _ , pr₁ p , refl
pull r h (k-snd a) (pr₂ s) refl with pull r h a s refl
... | _ , p , refl = _ , pr₂ p , refl
pull r h (k-app a b) (ap₁ s) refl with pull r h a s refl
... | _ , p , refl = _ , ap₁ p , refl
pull r h (k-app a b) (ap₂ s) refl with pull r h b s refl
... | _ , p , refl = _ , ap₂ p , refl
pull r h (k-fst (k-pair _ _ _)) fstβ refl = _ , fstβ , refl
pull r h (k-snd (k-pair _ _ _)) sndβ refl = _ , sndβ , refl
pull r h (k-app (k-lam _ y) x) beta refl = _ , beta , ren-β r x y
pull r h (k-app (k-app (k-app (k-global 0) _) _) k-unit) compute refl = _ , compute , refl
pull r h (k-app (k-app (k-global 1) k-unit) a) reset refl = a , reset , refl
pull r h t read e = focus r h t e read
