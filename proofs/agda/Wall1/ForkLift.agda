{-# OPTIONS --safe --without-K #-}

module Wall1.ForkLift where

-- Reconstruct a parallel step before inert substitution, including
-- beta under binders. There is no normalization hypothesis on t.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.GenericSubstitutionNaturality
open import Wall1.SpecializeDiamond
import Wall1.ConsumerSyntax as K
import Wall1.CompositionSyntax as C
import Wall1.SpecializeInert as I
import Wall1.ConsumerReplay as R

private variable
  V W : Set
  σ : Sub V W
  t : KTm V
  u : KTm W

Pull : (σ : Sub V W) → KTm V → KTm W → Set
Pull σ t u = Σ _ (λ v → Σ (t ⇒ v) (λ _ → subst σ v ≡ u))

pull : I.Quiet σ → (t : KTm _) → subst σ t ⇒ u → Pull σ t u
pull h (k-var x) p = _ , var , R.stays (I.inert-normal (h x)) (sequential p)
pull h (k-sort _) sort = _ , sort , refl
pull h (k-global _) glob = _ , glob , refl
pull h k-unit star = _ , star , refl
pull h k-unit-ty unitTy = _ , unitTy , refl
pull h (k-pi A b) (pi p q) with pull h A p | pull (I.up h) b q
... | (_ , p′ , refl) | (_ , q′ , refl) = _ , pi p′ q′ , refl
pull h (k-sigma A b) (sig p q) with pull h A p | pull (I.up h) b q
... | (_ , p′ , refl) | (_ , q′ , refl) = _ , sig p′ q′ , refl
pull h (k-lam A b) (lam p q) with pull h A p | pull (I.up h) b q
... | (_ , p′ , refl) | (_ , q′ , refl) = _ , lam p′ q′ , refl
pull h (k-pair A a b) (pair p q r) with pull h A p | pull h a q | pull h b r
... | (_ , p′ , refl) | (_ , q′ , refl) | (_ , r′ , refl) = _ , pair p′ q′ r′ , refl
pull {σ = σ} {u = u} h (k-app f x) s = go f (subst σ f) refl s
  where
  go : (g : KTm _) (g′ : KTm _) → subst σ g ≡ g′ → k-app g′ (subst σ x) ⇒ u → Pull σ (k-app g x) u
  go g _ eq (app p q) rewrite sym eq with pull h g p | pull h x q
  ... | (_ , p′ , refl) | (_ , q′ , refl) = _ , app p′ q′ , refl
  go g _ eq (beta p q) with I.old-lambda {σ = σ} h g (as-lam eq)
    where
    as-lam : ∀ {a A b} → a ≡ k-lam A b → I.Lambda a
    as-lam refl = I.lam _ _
  go (k-lam A b) _ refl (beta p q) | I.lam _ _ with pull (I.up h) b p | pull h x q
  ... | (b′ , p′ , refl) | (x′ , q′ , refl) = _ , beta p′ q′ , C.cut-subst σ x′ b′
pull {σ = σ} {u = u} h (k-fst f) s = go f (subst σ f) refl s
  where
  go : (g : KTm _) (g′ : KTm _) → subst σ g ≡ g′ → k-fst g′ ⇒ u → Pull σ (k-fst g) u
  go g _ eq (first p) rewrite sym eq with pull h g p
  ... | (_ , p′ , refl) = _ , first p′ , refl
  go g _ eq (fstβ p) with I.old-pair {σ = σ} h g (as-pair eq)
    where
    as-pair : ∀ {t A a b} → t ≡ k-pair A a b → I.Pair t
    as-pair refl = I.pair _ _ _
  go (k-pair A a b) _ refl (fstβ p) | I.pair _ _ _ with pull h a p
  ... | (_ , p′ , refl) = _ , fstβ p′ , refl
pull {σ = σ} {u = u} h (k-snd f) s = go f (subst σ f) refl s
  where
  go : (g : KTm _) (g′ : KTm _) → subst σ g ≡ g′ → k-snd g′ ⇒ u → Pull σ (k-snd g) u
  go g _ eq (second p) rewrite sym eq with pull h g p
  ... | (_ , p′ , refl) = _ , second p′ , refl
  go g _ eq (sndβ p) with I.old-pair {σ = σ} h g (as-pair eq)
    where
    as-pair : ∀ {t A a b} → t ≡ k-pair A a b → I.Pair t
    as-pair refl = I.pair _ _ _
  go (k-pair A a b) _ refl (sndβ p) | I.pair _ _ _ with pull h b p
  ... | (_ , p′ , refl) = _ , sndβ p′ , refl

pull-many : I.Quiet σ → (t : KTm _) → subst σ t ↠ u →
            Σ _ (λ v → Σ (t ↠ v) (λ _ → subst σ v ≡ u))
pull-many h t stop = _ , stop , refl
pull-many h t (step p ps) with pull h t p
... | (v , q , refl) with pull-many h v ps
... | (w , qs , e) = w , step q qs , e

to-normal : Normal u → t ≈ u → t ↠ u
to-normal n (meet _ p q) rewrite sym (R.stays n (to-stock q)) = p

body : ∀ {A B : KTm V} {a b} → k-lam A a ↠ k-lam B b → a ↠ b
body stop = stop
body (step (lam p q) ps) = step q (body ps)

-- Even a possibly divergent argument reaching a normal lambda on
-- the right has a preimage for that entire normal body.
lift-body : ∀ {A B : KTm W} {σ : Sub V (Lift W)} {b} →
            I.Quiet σ → (a : KTm V) → Normal (k-lam B b) →
            k-lam A (subst σ a) ≈ k-lam B b → Σ _ (λ v → subst σ v ≡ b)
lift-body h a n e with pull-many h a (body (to-normal n e))
... | (v , _ , f) = v , f
