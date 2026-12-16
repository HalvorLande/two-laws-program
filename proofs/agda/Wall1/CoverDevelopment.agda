{-# OPTIONS --safe --without-K #-}

module Wall1.CoverDevelopment where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import LawV2.GenericSubstitutionNaturality
open import Wall1.ReflectFixed using (Public; extend)
open import Wall1.ReflectBackend using (_×_)
import Wall1.ReflectFixed as P
import Wall1.CompositionSyntax as C
import Wall1.ConsumerSyntax as K
import Wall1.SpecializeDiamond as S

open import Wall1.CoverBody
open S using (dev; _⇒_; _↠_; Normal; stop; step)
private variable
  V W Z : Set
  a b t : KTm V
  α : V → Nat
  n : Nat

-- A normal target reached in n parallel steps is reached by n
-- iterations of complete development. The strip preserves the length
-- of the horizontal path. No normalization premise on the open term.
data Path {V : Set} : Nat → KTm V → KTm V → Set where
  done : ∀ {t} → Path 0 t t
  more : ∀ {n t u v} → t ⇒ u → Path n u v → Path (suc n) t v

count : a ↠ b → Σ _ (λ n → Path n a b)
count stop = 0 , done
count (step p q) with count q
... | n , r = suc n , more p r

push : Normal t → a ⇒ b → Path n a t → Path n b t
push h p done = change (R.stays h (S.sequential p))
  where
  open import Wall1.ConsumerReplay as R
  change : ∀ {a b : KTm _} → a ≡ b → Path 0 b a
  change refl = done
push h p (more q r) = more (S.triangle p) (push h (S.triangle q) r)

many : Nat → KTm V → KTm V
many zero t = t
many (suc n) t = many n (dev t)

reduces : ∀ n (t : KTm V) → t ↠ many n t
reduces zero t = stop
reduces (suc n) t = step (S.triangle (S.stay t)) (reduces n (dev t))

reaches : Normal b → Path n a b → many n a ≡ b
reaches h done = refl
reaches h (more p q) = reaches h (push h (S.triangle p) q)

-- Development commutes with weakening and arbitrary renaming.
dev-ren : ∀ (i : V → W) t → dev (rename i t) ≡ rename i (dev t)
dev-ren i (k-pi A b) = cong₂ k-pi (dev-ren i A) (dev-ren (lift-ren i) b)
dev-ren i (k-sigma A b) = cong₂ k-sigma (dev-ren i A) (dev-ren (lift-ren i) b)
dev-ren i (k-lam A b) = cong₂ k-lam (dev-ren i A) (dev-ren (lift-ren i) b)
dev-ren i (k-pair A a b) = cong₃ k-pair (dev-ren i A) (dev-ren i a) (dev-ren i b)
dev-ren i (k-app (k-sort n) u) = cong₂ k-app (dev-ren i (k-sort n)) (dev-ren i u)
dev-ren i (k-app (k-global g) u) = cong₂ k-app (dev-ren i (k-global g)) (dev-ren i u)
dev-ren i (k-app (k-var x) u) = cong₂ k-app (dev-ren i (k-var x)) (dev-ren i u)
dev-ren i (k-app k-unit u) = cong₂ k-app (dev-ren i k-unit) (dev-ren i u)
dev-ren i (k-app k-unit-ty u) = cong₂ k-app (dev-ren i k-unit-ty) (dev-ren i u)
dev-ren i (k-app (k-pi A b) u) = cong₂ k-app (dev-ren i (k-pi A b)) (dev-ren i u)
dev-ren i (k-app (k-lam A b) u) = trans (cong₂ C.cut (dev-ren i u) (dev-ren (lift-ren i) b))
  (sym (C.cut-rename i (dev u) (dev b)))
dev-ren i (k-app (k-sigma A b) u) = cong₂ k-app (dev-ren i (k-sigma A b)) (dev-ren i u)
dev-ren i (k-app (k-app f a) u) = cong₂ k-app (dev-ren i (k-app f a)) (dev-ren i u)
dev-ren i (k-app (k-pair A a b) u) = cong₂ k-app (dev-ren i (k-pair A a b)) (dev-ren i u)
dev-ren i (k-app (k-fst p) u) = cong₂ k-app (dev-ren i (k-fst p)) (dev-ren i u)
dev-ren i (k-app (k-snd p) u) = cong₂ k-app (dev-ren i (k-snd p)) (dev-ren i u)
dev-ren i (k-fst (k-sort n)) = cong k-fst (dev-ren i (k-sort n))
dev-ren i (k-fst (k-global g)) = cong k-fst (dev-ren i (k-global g))
dev-ren i (k-fst (k-var x)) = cong k-fst (dev-ren i (k-var x))
dev-ren i (k-fst k-unit) = cong k-fst (dev-ren i k-unit)
dev-ren i (k-fst k-unit-ty) = cong k-fst (dev-ren i k-unit-ty)
dev-ren i (k-fst (k-pi A b)) = cong k-fst (dev-ren i (k-pi A b))
dev-ren i (k-fst (k-lam A b)) = cong k-fst (dev-ren i (k-lam A b))
dev-ren i (k-fst (k-sigma A b)) = cong k-fst (dev-ren i (k-sigma A b))
dev-ren i (k-fst (k-app f a)) = cong k-fst (dev-ren i (k-app f a))
dev-ren i (k-fst (k-pair A a b)) = dev-ren i a
dev-ren i (k-fst (k-fst p)) = cong k-fst (dev-ren i (k-fst p))
dev-ren i (k-fst (k-snd p)) = cong k-fst (dev-ren i (k-snd p))
dev-ren i (k-snd (k-sort n)) = cong k-snd (dev-ren i (k-sort n))
dev-ren i (k-snd (k-global g)) = cong k-snd (dev-ren i (k-global g))
dev-ren i (k-snd (k-var x)) = cong k-snd (dev-ren i (k-var x))
dev-ren i (k-snd k-unit) = cong k-snd (dev-ren i k-unit)
dev-ren i (k-snd k-unit-ty) = cong k-snd (dev-ren i k-unit-ty)
dev-ren i (k-snd (k-pi A b)) = cong k-snd (dev-ren i (k-pi A b))
dev-ren i (k-snd (k-lam A b)) = cong k-snd (dev-ren i (k-lam A b))
dev-ren i (k-snd (k-sigma A b)) = cong k-snd (dev-ren i (k-sigma A b))
dev-ren i (k-snd (k-app f a)) = cong k-snd (dev-ren i (k-app f a))
dev-ren i (k-snd (k-pair A a b)) = dev-ren i b
dev-ren i (k-snd (k-fst p)) = cong k-snd (dev-ren i (k-fst p))
dev-ren i (k-snd (k-snd p)) = cong k-snd (dev-ren i (k-snd p))
dev-ren i (k-var x) = refl
dev-ren i (k-global g) = refl
dev-ren i (k-sort n) = refl
dev-ren i k-unit = refl
dev-ren i k-unit-ty = refl

-- A template can duplicate computations but cannot apply one of
-- these computations as a function. Only complete positions are holes.
private
  app-step : ∀ {f : KTm V} {a n} → Public α n f →
             dev (k-app f a) ≡ k-app (dev f) (dev a)
  app-step P.level = refl
  app-step P.star = refl
  app-step P.unit = refl
  app-step (P.name _) = refl
  app-step (P.motive _) = refl
  app-step (P.feed _ _) = refl

through : ∀ {δ : W → Nat} {σ : Sub V W} → Respect α δ σ →
          Public α n t → dev (subst σ t) ≡ subst (dev ∘ σ) t
through h P.level = refl
through h P.star = refl
through h P.unit = refl
through h (P.name _) = refl
through {σ = σ} h (P.motive {A} p) =
  cong (λ t → k-app (k-global 0) (k-lam k-unit-ty t))
    (trans (through (above h) p) (subst-cong agree A))
  where
  agree : (dev ∘ lift-sub σ) ≗ lift-sub (dev ∘ σ)
  agree bound = refl
  agree (free x) = dev-ren free (σ x)
through {σ = σ} h (P.feed {a = u} f a) = trans (at {a = subst σ u} h f refl)
  (cong₂ k-app (through h f) (through h a))
  where
  at : ∀ {V W n m a} {α : V → Nat} {δ : W → Nat} {σ : Sub V W} {f} →
       Respect α δ σ → Public α n f → n ≡ suc m →
       dev (k-app (subst σ f) a) ≡ k-app (dev (subst σ f)) (dev a)
  at {a = a} h (P.name x) e = app-step {a = a} (Respect.positive h x e)
  at h (P.motive _) _ = refl
  at h (P.feed _ _) _ = refl

dev-fill : ∀ {δ : Z → Nat} {T} (i : Z → V) → (∀ z → δ z ≡ α (i z)) → Both δ T → ∀ a b →
           dev (fill i T a b) ≡ fill i T (dev a) (dev b)
dev-fill {α = α} {δ = δ} {T} i ar h a b = trans (through ok (body h)) (subst-cong agree T)
  where
  -- Use the original template arities on its permanent names.
  ok : Respect (extend (extend δ)) α (slots i a b)
  Respect.positive ok bound ()
  Respect.positive ok (free bound) ()
  Respect.positive ok (free (free x)) e = change (trans (sym e) (ar x)) (P.name (i x))
    where
    change : ∀ {m n t} → m ≡ n → Public α n t → Public α m t
    change refl q = q
  agree : (dev ∘ slots i a b) ≗ slots i (dev a) (dev b)
  agree bound = refl
  agree (free bound) = refl
  agree (free (free x)) = refl
