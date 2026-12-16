{-# OPTIONS --safe --without-K #-}

-- Shape of a stock-normal four-rule expression. A positive remaining
-- arity describes an internal prefix of a call, never a public result.
module Wall1.ReflectFixed where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import LawV2.GenericSubstitutionNaturality
open import Wall1.SpecializeDiamond using (Normal)
import Wall1.ConsumerSyntax as K
open import Wall1.SpecializeInert using (Lambda; Pair; lam; pair)

private variable
  V W X : Set
  α : V → Nat
  δ : W → Nat
  n m : Nat
  t f a : KTm V
  σ : Sub V W

extend : (V → Nat) → Lift V → Nat
extend α bound = 0
extend α (free x) = α x

-- Global 0 is the unique opaque Unit head. It first takes an explicit
-- lambda (and only here can a lambda occur), then the base and index.
data Public {V : Set} (α : V → Nat) : Nat → KTm V → Set where
  level : ∀ {i} → Public α 0 (k-sort i)
  unit : Public α 0 k-unit-ty
  star : Public α 0 k-unit
  name : ∀ x → Public α (α x) (k-var x)
  motive : ∀ {A} → Public (extend α) 0 A →
           Public α 2 (k-app (k-global 0) (k-lam k-unit-ty A))
  feed : ∀ {n f a} → Public α (suc n) f → Public α 0 a → Public α n (k-app f a)

arity : Public α n t → Public α m t → n ≡ m
arity level level = refl
arity unit unit = refl
arity star star = refl
arity (name x) (name .x) = refl
arity (motive p) (motive q) = refl
arity (motive p) (feed () q)
arity (feed () p) (motive q)
arity (feed p a) (feed q b) with arity p q
... | refl = refl

private
  transport : n ≡ m → Public α m t → Public α n t
  transport refl h = h

ren : ∀ {α : V → Nat} {δ : W → Nat} (ρ : V → W) →
      (∀ x → α x ≡ δ (ρ x)) → ∀ {n t} → Public α n t → Public δ n (rename ρ t)
ren ρ h level = level
ren ρ h unit = unit
ren ρ h star = star
ren ρ h (name x) = transport (h x) (name (ρ x))
ren {α = α} {δ} ρ h (motive p) = motive (ren (lift-ren ρ) up p)
  where
  up : ∀ x → extend α x ≡ extend δ (lift-ren ρ x)
  up bound = refl
  up (free x) = h x
ren ρ h (feed p q) = feed (ren ρ h p) (ren ρ h q)

-- In particular keep the earlier slots as names with their own arity
-- and replace the arity-zero formal arguments with arbitrary completed
-- public expressions. No injectivity or separation is required.
Fixed : (V → Nat) → (W → Nat) → Sub V W → Set
Fixed α δ σ = ∀ x → Public δ (α x) (σ x)

lift : Fixed α δ σ → Fixed (extend α) (extend δ) (lift-sub σ)
lift h bound = name _
lift h (free x) = ren free (λ _ → refl) (h x)

forward : Fixed α δ σ → Public α n t → Public δ n (subst σ t)
forward h level = level
forward h unit = unit
forward h star = star
forward h (name x) = h x
forward h (motive p) = motive (forward (lift h) p)
forward h (feed p q) = feed (forward h p) (forward h q)

no-lam : Public α n t → Lambda t → K.Empty
no-lam () (lam _ _)

no-pair : Public α n t → Pair t → K.Empty
no-pair () (pair _ _ _)

normal : Public α n t → Normal t
normal level ()
normal unit ()
normal star ()
normal (name _) ()
normal (motive h) (K.ap₁ ())
normal (motive h) (K.ap₂ (K.lam₁ ()))
normal (motive h) (K.ap₂ (K.lam₂ s)) = normal h s
normal (feed f a) (K.ap₁ s) = normal f s
normal (feed f a) (K.ap₂ s) = normal a s
normal (feed () _) K.beta

private
  absurd : {A : Set} → K.Empty → A
  absurd ()

  global : Fixed α δ σ → ∀ t → subst σ t ≡ k-global 0 → t ≡ k-global 0
  global h (k-var x) eq = absurd (fail (h x) eq)
    where
    fail : ∀ {t n} → Public _ n t → t ≡ k-global 0 → K.Empty
    fail () refl
  global h (k-global _) refl = refl
  global h (k-sort _) ()
  global h k-unit ()
  global h k-unit-ty ()
  global h (k-pi _ _) ()
  global h (k-lam _ _) ()
  global h (k-sigma _ _) ()
  global h (k-app _ _) ()
  global h (k-pair _ _ _) ()
  global h (k-fst _) ()
  global h (k-snd _) ()

lambda-origin : Fixed α δ σ → ∀ t → Lambda (subst σ t) → Lambda t
lambda-origin h (k-var x) p = absurd (no-lam (h x) p)
lambda-origin h (k-lam _ _) _ = lam _ _
lambda-origin h (k-sort _) ()
lambda-origin h (k-global _) ()
lambda-origin h k-unit ()
lambda-origin h k-unit-ty ()
lambda-origin h (k-pi _ _) ()
lambda-origin h (k-sigma _ _) ()
lambda-origin h (k-app _ _) ()
lambda-origin h (k-pair _ _ _) ()
lambda-origin h (k-fst _) ()
lambda-origin h (k-snd _) ()

pair-origin : Fixed α δ σ → ∀ t → Pair (subst σ t) → Pair t
pair-origin h (k-var x) p = absurd (no-pair (h x) p)
pair-origin h (k-pair _ _ _) _ = pair _ _ _
pair-origin h (k-sort _) ()
pair-origin h (k-global _) ()
pair-origin h k-unit ()
pair-origin h k-unit-ty ()
pair-origin h (k-pi _ _) ()
pair-origin h (k-sigma _ _) ()
pair-origin h (k-app _ _) ()
pair-origin h (k-lam _ _) ()
pair-origin h (k-fst _) ()
pair-origin h (k-snd _) ()

open import Agda.Builtin.Sigma using (Σ; _,_)

-- The only annotation fixed by the public grammar is Unit at a motive.
-- For a checked normal E application this already follows from checking
-- its first argument against Π(U,Sort0). For a raw term we explicitly
-- require that substitution does not repair a wrong annotation there.
Guard : Sub V W → KTm V → Set
Guard σ (k-app f a) = Σ (Guard σ f) λ _ → Σ (Guard σ a) λ _ →
  ∀ {A b} → f ≡ k-global 0 → a ≡ k-lam A b → subst σ A ≡ k-unit-ty → A ≡ k-unit-ty
Guard σ (k-lam _ b) = Guard (lift-sub σ) b
Guard σ _ = ⊤

-- At arbitrary arity the spine of the generic term is reconstructed.
-- Variables can collapse but they cannot change the remaining arity.
reflect : Fixed α δ σ → ∀ t → Guard σ t → Public δ n (subst σ t) → Public α n t
reflect h (k-var x) d p = transport (arity p (h x)) (name x)
reflect h (k-sort i) d level = level
reflect h k-unit d star = star
reflect h k-unit-ty d unit = unit
reflect h (k-lam _ _) d ()
reflect h (k-pi _ _) d ()
reflect h (k-sigma _ _) d ()
reflect h (k-global _) d ()
reflect h (k-pair _ _ _) d ()
reflect h (k-fst _) d ()
reflect h (k-snd _) d ()
reflect {α = α} {δ = δ} {σ = σ} {n} h (k-app f a) d s = go f a _ _ refl refl d s
  where
  go : ∀ {k} f a f′ a′ → subst σ f ≡ f′ → subst σ a ≡ a′ →
       Guard σ (k-app f a) → Public δ k (k-app f′ a′) → Public α k (k-app f a)
  go f a _ _ fe ae (gf , ga , _) (feed p q) rewrite sym fe | sym ae =
    feed (reflect h f gf p) (reflect h a ga q)
  go f a _ _ fe ae _ (motive p) with global h f fe | lambda-origin h a (as-lam ae)
    where
    as-lam : ∀ {t A b} → t ≡ k-lam A b → Lambda t
    as-lam refl = lam _ _
  go .(k-global 0) (k-lam A b) _ _ refl ae (_ , gb , ok) (motive p) | refl | lam _ _
    with ok refl refl (dom ae)
    where
    dom : ∀ {A B : KTm W} {b c} → k-lam A b ≡ k-lam B c → A ≡ B
    dom refl = refl
  go .(k-global 0) (k-lam .k-unit-ty b) _ _ refl refl (_ , gb , ok) (motive p)
    | refl | lam _ _ | refl = motive (reflect (lift h) b gb p)

-- If no variable is instantiated by the literal type U, even this
-- local annotation check is vacuous. The point is k-unit, not k-unit-ty.
NoType : Sub V W → Set
NoType σ = ∀ x → σ x ≡ k-unit-ty → K.Empty

private
  unrename : ∀ (ρ : V → W) t → rename ρ t ≡ k-unit-ty → t ≡ k-unit-ty
  unrename ρ k-unit-ty q = refl
  unrename ρ (k-var _) ()
  unrename ρ (k-sort _) ()
  unrename ρ (k-global _) ()
  unrename ρ k-unit ()
  unrename ρ (k-pi _ _) ()
  unrename ρ (k-sigma _ _) ()
  unrename ρ (k-lam _ _) ()
  unrename ρ (k-app _ _) ()
  unrename ρ (k-pair _ _ _) ()
  unrename ρ (k-fst _) ()
  unrename ρ (k-snd _) ()

  above : NoType σ → NoType (lift-sub σ)
  above h bound ()
  above {σ = σ} h (free x) eq = h x (unrename free (σ x) eq)

  unsubst : NoType σ → ∀ t → subst σ t ≡ k-unit-ty → t ≡ k-unit-ty
  unsubst h k-unit-ty q = refl
  unsubst h (k-var x) q = absurd (h x q)
  unsubst h (k-sort _) ()
  unsubst h (k-global _) ()
  unsubst h k-unit ()
  unsubst h (k-pi _ _) ()
  unsubst h (k-sigma _ _) ()
  unsubst h (k-lam _ _) ()
  unsubst h (k-app _ _) ()
  unsubst h (k-pair _ _ _) ()
  unsubst h (k-fst _) ()
  unsubst h (k-snd _) ()

automatic : NoType σ → ∀ t → Guard σ t
automatic h (k-app f a) = automatic h f , automatic h a , (λ {A} _ _ → unsubst h A)
automatic h (k-lam A b) = automatic (above h) b
automatic h (k-var _) = tt
automatic h (k-sort _) = tt
automatic h (k-global _) = tt
automatic h k-unit = tt
automatic h k-unit-ty = tt
automatic h (k-pi _ _) = tt
automatic h (k-sigma _ _) = tt
automatic h (k-pair _ _ _) = tt
automatic h (k-fst _) = tt
automatic h (k-snd _) = tt
