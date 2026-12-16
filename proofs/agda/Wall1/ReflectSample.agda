{-# OPTIONS --safe --without-K #-}

module Wall1.ReflectSample where

-- Reconstruct a parallel step before inert substitution, including
-- beta under binders. Generalizes ForkLift from inert Unit trees to
-- arbitrary arity-preserving public images. There is no normalization hypothesis on t.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.GenericSubstitutionNaturality
open import Wall1.SpecializeDiamond hiding (forward; ren; lift)
open import Wall1.ReflectFixed
open import Wall1.ForkLift using (to-normal)
open import Agda.Builtin.Nat using (Nat; zero; suc)
import Wall1.ConsumerSyntax as K
import Wall1.CompositionSyntax as C
import Wall1.SpecializeInert as I
import Wall1.ConsumerReplay as R

private variable
  V W : Set
  α : V → Nat
  δ : W → Nat
  n : Nat
  σ : Sub V W
  t a b : KTm V
  u : KTm W

Pull : (σ : Sub V W) → KTm V → KTm W → Set
Pull σ t u = Σ _ (λ v → Σ (t ⇒ v) (λ _ → subst σ v ≡ u))

pull : Fixed α δ σ → (t : KTm _) → subst σ t ⇒ u → Pull σ t u
pull h (k-var x) p = _ , var , R.stays (normal (h x)) (sequential p)
pull h (k-sort _) sort = _ , sort , refl
pull h (k-global _) glob = _ , glob , refl
pull h k-unit star = _ , star , refl
pull h k-unit-ty unitTy = _ , unitTy , refl
pull h (k-pi A b) (pi p q) with pull h A p | pull (lift h) b q
... | (_ , p′ , refl) | (_ , q′ , refl) = _ , pi p′ q′ , refl
pull h (k-sigma A b) (sig p q) with pull h A p | pull (lift h) b q
... | (_ , p′ , refl) | (_ , q′ , refl) = _ , sig p′ q′ , refl
pull h (k-lam A b) (lam p q) with pull h A p | pull (lift h) b q
... | (_ , p′ , refl) | (_ , q′ , refl) = _ , lam p′ q′ , refl
pull h (k-pair A a b) (pair p q r) with pull h A p | pull h a q | pull h b r
... | (_ , p′ , refl) | (_ , q′ , refl) | (_ , r′ , refl) = _ , pair p′ q′ r′ , refl
pull {σ = σ} {u = u} h (k-app f x) s = go f (subst σ f) refl s
  where
  go : (g : KTm _) (g′ : KTm _) → subst σ g ≡ g′ → k-app g′ (subst σ x) ⇒ u → Pull σ (k-app g x) u
  go g _ eq (app p q) rewrite sym eq with pull h g p | pull h x q
  ... | (_ , p′ , refl) | (_ , q′ , refl) = _ , app p′ q′ , refl
  go g _ eq (beta p q) with lambda-origin {σ = σ} h g (as-lam eq)
    where
    as-lam : ∀ {a A b} → a ≡ k-lam A b → I.Lambda a
    as-lam refl = I.lam _ _
  go (k-lam A b) _ refl (beta p q) | I.lam _ _ with pull (lift h) b p | pull h x q
  ... | (b′ , p′ , refl) | (x′ , q′ , refl) = _ , beta p′ q′ , C.cut-subst σ x′ b′
pull {σ = σ} {u = u} h (k-fst f) s = go f (subst σ f) refl s
  where
  go : (g : KTm _) (g′ : KTm _) → subst σ g ≡ g′ → k-fst g′ ⇒ u → Pull σ (k-fst g) u
  go g _ eq (first p) rewrite sym eq with pull h g p
  ... | (_ , p′ , refl) = _ , first p′ , refl
  go g _ eq (fstβ p) with pair-origin {σ = σ} h g (as-pair eq)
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
  go g _ eq (sndβ p) with pair-origin {σ = σ} h g (as-pair eq)
    where
    as-pair : ∀ {t A a b} → t ≡ k-pair A a b → I.Pair t
    as-pair refl = I.pair _ _ _
  go (k-pair A a b) _ refl (sndβ p) | I.pair _ _ _ with pull h b p
  ... | (_ , p′ , refl) = _ , sndβ p′ , refl

pull-many : Fixed α δ σ → (t : KTm _) → subst σ t ↠ u →
            Σ _ (λ v → Σ (t ↠ v) (λ _ → subst σ v ≡ u))
pull-many h t stop = _ , stop , refl
pull-many h t (step p ps) with pull h t p
... | (v , q , refl) with pull-many h v ps
... | (w , qs , e) = w , step q qs , e

-- Actual normality, in addition to the parallel lifting result.
private
  no-lambda : Normal (k-app a b) → I.Lambda a → K.Empty
  no-lambda h (I.lam _ _) = h K.beta

  no-first : Normal (k-fst a) → I.Pair a → K.Empty
  no-first h (I.pair _ _ _) = h K.fstβ

  no-second : Normal (k-snd a) → I.Pair a → K.Empty
  no-second h (I.pair _ _ _) = h K.sndβ

  build : Normal a → Normal b → (I.Lambda a → K.Empty) → Normal (k-app a b)
  build f g q K.beta = q (I.lam _ _)
  build f g q (K.ap₁ s) = f s
  build f g q (K.ap₂ s) = g s

  left : Normal a → (I.Pair a → K.Empty) → Normal (k-fst a)
  left h q K.fstβ = q (I.pair _ _ _)
  left h q (K.pr₁ s) = h s

  right : Normal a → (I.Pair a → K.Empty) → Normal (k-snd a)
  right h q K.sndβ = q (I.pair _ _ _)
  right h q (K.pr₂ s) = h s

preserve : Fixed α δ σ → (t : KTm _) → Normal t → Normal (subst σ t)
preserve h (k-var x) n = normal (h x)
preserve h (k-sort _) n ()
preserve h (k-global _) n ()
preserve h k-unit-ty n ()
preserve h k-unit n ()
preserve h (k-pi A t) n (K.pi₁ q) = preserve h A (λ s → n (K.pi₁ s)) q
preserve h (k-pi A t) n (K.pi₂ q) = preserve (lift h) t (λ s → n (K.pi₂ s)) q
preserve h (k-sigma A t) n (K.sum₁ q) = preserve h A (λ s → n (K.sum₁ s)) q
preserve h (k-sigma A t) n (K.sum₂ q) = preserve (lift h) t (λ s → n (K.sum₂ s)) q
preserve h (k-lam A t) n (K.lam₁ q) = preserve h A (λ s → n (K.lam₁ s)) q
preserve h (k-lam A t) n (K.lam₂ q) = preserve (lift h) t (λ s → n (K.lam₂ s)) q
preserve h (k-pair A a b) n (K.pair₀ q) = preserve h A (λ s → n (K.pair₀ s)) q
preserve h (k-pair A a b) n (K.pair₁ q) = preserve h a (λ s → n (K.pair₁ s)) q
preserve h (k-pair A a b) n (K.pair₂ q) = preserve h b (λ s → n (K.pair₂ s)) q
preserve h (k-app a b) n = build (preserve h a (λ s → n (K.ap₁ s)))
  (preserve h b (λ s → n (K.ap₂ s))) (λ p → no-lambda n (lambda-origin h a p))
preserve h (k-fst a) n = left (preserve h a (λ s → n (K.pr₁ s))) (λ p → no-first n (pair-origin h a p))
preserve h (k-snd a) n = right (preserve h a (λ s → n (K.pr₂ s))) (λ p → no-second n (pair-origin h a p))


-- A single stock observation already provides a public reduct before
-- specialization. The argument uses no termination of the old term.
Witness : (V → Nat) → Nat → Sub V W → KTm V → KTm W → Set
Witness α n σ t u = Σ _ λ v → Σ (t ↠ v) λ _ → Σ (Public α n v) λ _ → subst σ v ≡ u

guarded : Fixed α δ σ → (∀ {v} → t ↠ v → Guard σ v) →
          Public δ n u → subst σ t ≈ u → Witness α n σ t u
guarded {t = t} h g p e with pull-many h t (to-normal (normal p) e)
... | v , q , refl = v , q , reflect h v (g q) p , refl

one-sample : Fixed α δ σ → NoType σ → Public δ n u → subst σ t ≈ u →
             Witness α n σ t u
one-sample h g = guarded h (λ {v} _ → automatic g v)

at-normal : Fixed α δ σ → Normal t → Guard σ t →
            Public δ n u → subst σ t ≈ u → Public α n t
at-normal {t = t} h old g p e with unique (preserve h t old) (normal p) e
... | refl = reflect h t g p

-- In the forward direction, any public reduct, once found, works for
-- every later fixed-prefix sample. The public reduct itself is unique.
deliver : Fixed α δ σ → ∀ {v} → t ↠ v → Public α n v →
          Σ _ λ u → Σ (Public δ n u) λ _ → subst σ t ≈ u
deliver {σ = σ} h {v} r p = subst σ v , forward h p , move σ (meet v r stop)

determined : ∀ {v w} → t ↠ v → Public α n v → t ↠ w → Public α n w → v ≡ w
determined r p s q = unique (normal p) (normal q) (confluent r s)
