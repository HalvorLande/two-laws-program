{-# OPTIONS --safe --without-K #-}

module Wall1.CoverImage where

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
open import Wall1.CoverRelation
open import Wall1.CoverInverse using (Form; pull)
open import Wall1.CoverForward using (Presented; Allowed; Ready; neutral; ready; entry)
open import Wall1.ReflectAssignment using (app-cong)
import Wall1.CoverForward as F
import Wall1.CoverInverse as I

private variable
  Z V W : Set
  M : Z → Set
  α : Z → Nat
  δ : V → Nat
  i : Z → V
  n : Nat
  a b : KTm V
  σ : Sub V V

-- Select any number of binary operations at once. Marks must include
-- the replaced operations. The reverse direction below specifies
-- exactly what a mark must expose for the extra motive to work.
data Choice {V : Set} (α : V → Nat) (M : V → Set) (x : V) : KTm V → Set where
  keep : Choice α M x (k-var x)
  change : ∀ {A B T} → M x → α x ≡ 2 → Both α T → Choice α M x (k-lam A (k-lam B T))

Run : (V → Nat) → (V → Set) → Sub V V → Set
Run α M σ = ∀ x → Choice α M x (σ x)

allowed : Run δ M σ → Allowed δ σ
allowed {σ = σ} h x = go (h x)
  where
  go : ∀ {α M x t} → Choice {V = _} α M x t → F.Choice α x t
  go keep = F.keep
  go (change m e p) = F.replace e (body p)

prepare : ∀ {V} (T : KTm (Lift (Lift V))) → start id T ≡ T
prepare T = trans (subst-cong (λ { bound → refl ; (free bound) → refl ; (free (free x)) → refl }) T)
  (subst-id T)

initial : ∀ {x t} → Choice δ M x t → Rel δ M id (k-var x) t
initial keep = var _
initial (change {A} {B} {T} m e p) = fix (prepare T) (head m e p)
  where
  fix : ∀ {V a b t} {α : V → Nat} {M i} {A : KTm V} {B} → a ≡ b →
        Rel α M i t (k-lam A (k-lam B a)) → Rel α M i t (k-lam A (k-lam B b))
  fix refl r = r

-- Relate the original input to its literal simultaneous substitution.
literal : (∀ x → Rel α M i (k-var x) (σ x)) → ∀ t → Rel α M i t (subst σ t)
literal h (k-var x) = h x
literal h (k-sort n) = level n
literal h k-unit = star
literal h k-unit-ty = unit
literal h (k-global g) = global g
literal h (k-app f a) = app (literal h f) (literal h a)
literal h (k-pi A b) = pi (literal h A)
  (literal (λ { bound → var _ ; (free x) → ren free (λ _ → refl) (h x) }) b)
literal h (k-lam A b) = lam (literal h A)
  (literal (λ { bound → var _ ; (free x) → ren free (λ _ → refl) (h x) }) b)
literal h (k-sigma A b) = sigma (literal h A)
  (literal (λ { bound → var _ ; (free x) → ren free (λ _ → refl) (h x) }) b)
literal h (k-pair A a b) = pair (literal h A) (literal h a) (literal h b)
literal h (k-fst p) = fst (literal h p)
literal h (k-snd p) = snd (literal h p)

inverse : Run δ M σ → Presented δ (subst σ a) →
          Σ _ (λ t → (a S.↠ t) × Form M id δ 0 t)
inverse {a = a} h = pull (literal (λ x → initial (h x)) a)

-- A family replacement supplies a public lambda after just one
-- argument. Only the marked cases need this additional property.
Partial : (Z → Set) → (Z → V) → (V → Nat) → Sub V V → Set
Partial M i δ σ = ∀ x → M x → ∀ {a} → Presented δ a →
  Σ _ (λ b → Public (extend δ) 0 b × (k-app (σ (i x)) a S.≈ k-lam k-unit-ty b))

-- This form is stable under introduction of a new local, including
-- occurrences of another marked family inside the motive.
Families : (Z → Set) → (Z → V) → (V → Nat) → Sub V V → Set
Families M i δ σ = ∀ x → M x →
  Σ _ λ A → Σ _ λ T → Public (extend (extend δ)) 0 T ×
    (σ (i x) S.≈ k-lam A (k-lam k-unit-ty T))

lift-family : Families M i δ σ → Families M (higher i) (extend δ) (lift-sub σ)
lift-family {δ = δ} h x m with h x m
... | A , T , p , e = _ , _ , P.ren (lift-ren (lift-ren free)) stable p , S.respect (S.ren free) e
  where
  stable : ∀ i → extend (extend δ) i ≡
    extend (extend (extend δ)) (lift-ren (lift-ren free) i)
  stable bound = refl
  stable (free bound) = refl
  stable (free (free i)) = refl

expose : Families M i δ σ → Partial M i δ σ
expose h x m (a , p , e) with h x m
... | A , T , q , r = _ , F.partial p q ,
  S.via (app-cong r e) (S.forward (S.step (S.beta (S.stay _) (S.stay a)) S.stop))

show-form : Allowed δ σ → Families M i δ σ → Form M i δ n a → Ready δ n (subst σ a)
show-form h r I.universe = neutral P.level
show-form h r I.owner = neutral P.unit
show-form h r I.point = neutral P.star
show-form h r (I.name x) = entry (h x)
show-form h r (I.feed p q) = show-form h r p (show-form h r q)
show-form {σ = σ} {i = i} h r (I.motive p) (a , q , u) (b , t , v) with show-form (F.lift h) (lift-family {i = i} {σ = σ} r) p
... | c , d , e = _ , P.feed (P.feed (P.motive d) q) t ,
  app-cong (app-cong (app-cong S.same (S.respect (S.lam S.unitTy) e)) u) v
show-form {σ = σ} {i = i} h r (I.partial {x} m p) (a , q , u) (b , t , v) with expose {i = i} {σ = σ} r x m (show-form h r p)
... | c , d , e = _ , P.feed (P.feed (P.motive d) q) t ,
  app-cong (app-cong (app-cong S.same e) u) v

-- For binary families this gives the exact preimage, even on raw terms.
converse : Allowed δ σ → Families M id δ σ → a S.↠ b → Form M id δ 0 b →
           Presented δ (subst σ a)
converse {σ = σ} h r q p with show-form h r p
... | u , d , e = u , d , S.via (S.move σ (S.forward q)) e
