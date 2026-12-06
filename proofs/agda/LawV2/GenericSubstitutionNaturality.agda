{-# OPTIONS --safe --without-K #-}

module LawV2.GenericSubstitutionNaturality where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)

------------------------------------------------------------------------
-- Scope and authority (JG2b2b3a + JG2b2b3b)
------------------------------------------------------------------------
--
-- This module mechanizes the generic substitution metatheory (JG2b2b3a)
-- and the nine-sort indexed-interface functor laws (JG2b2b3b) for the
-- complete 12-form `pen-kernel` dependent-core term calculus:
--
--   Sort, Var, Global, Pi, Sigma, Lambda, Apply, Pair, First, Second,
--   UnitType, Unit.
--
-- Every theorem is proved structurally over arbitrary open contexts
-- (represented intrinsically by variable types V : Set and binder
-- extension Lift V) with ZERO postulates under `--safe --without-K`.
--
-- Target-blindness: zero stage names, zero step counts, zero archived
-- novelty values, and zero semantic-register dependencies.

------------------------------------------------------------------------
-- 1. Equality and basic combinators
------------------------------------------------------------------------

infix 4 _≗_
infixr 9 _∘_
infixr 9 _∘s_

cong : {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

cong₂ :
  {A B C : Set} (f : A → B → C) {x x′ : A} {y y′ : B} →
  x ≡ x′ → y ≡ y′ → f x y ≡ f x′ y′
cong₂ f refl refl = refl

cong₃ :
  {A B C D : Set} (f : A → B → C → D)
  {x x′ : A} {y y′ : B} {z z′ : C} →
  x ≡ x′ → y ≡ y′ → z ≡ z′ → f x y z ≡ f x′ y′ z′
cong₃ f refl refl refl = refl

sym : {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

trans : {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

_≗_ : {A B : Set} → (A → B) → (A → B) → Set
f ≗ g = (x : _) → f x ≡ g x

id : {A : Set} → A → A
id x = x

_∘_ : {A B C : Set} → (B → C) → (A → B) → A → C
(g ∘ f) x = g (f x)

data ⊤ : Set where
  tt : ⊤

data Fin : Nat → Set where
  fzero : {n : Nat} → Fin (suc n)
  fsuc  : {n : Nat} → Fin n → Fin (suc n)

map-list : {A B : Set} → (A → B) → List A → List B
map-list f []       = []
map-list f (x ∷ xs) = f x ∷ map-list f xs

map-list-id : {A : Set} (xs : List A) → map-list id xs ≡ xs
map-list-id []       = refl
map-list-id (x ∷ xs) = cong (x ∷_) (map-list-id xs)

map-list-comp :
  {A B C : Set} (g : B → C) (f : A → B) (xs : List A) →
  map-list g (map-list f xs) ≡ map-list (g ∘ f) xs
map-list-comp g f []       = refl
map-list-comp g f (x ∷ xs) = cong (g (f x) ∷_) (map-list-comp g f xs)

map-list-ext :
  {A B : Set} {f g : A → B} →
  f ≗ g →
  (xs : List A) →
  map-list f xs ≡ map-list g xs
map-list-ext ext []       = refl
map-list-ext ext (x ∷ xs) = cong₂ _∷_ (ext x) (map-list-ext ext xs)

------------------------------------------------------------------------
-- 2. Binder lifting and exact 12-form `pen-kernel` term calculus
------------------------------------------------------------------------

-- Context extension by one dependent binder (matches `PiBody`, `SigmaBody`,
-- `LambdaBody` in JG2b2b0).
data Lift (V : Set) : Set where
  bound : Lift V
  free  : V → Lift V

lift-ren : {V W : Set} → (V → W) → Lift V → Lift W
lift-ren ρ bound    = bound
lift-ren ρ (free x) = free (ρ x)

lift-ren-id : {V : Set} → lift-ren (id {V}) ≗ id
lift-ren-id bound    = refl
lift-ren-id (free _) = refl

lift-ren-comp :
  {U V W : Set} (ρ₂ : V → W) (ρ₁ : U → V) →
  (lift-ren ρ₂ ∘ lift-ren ρ₁) ≗ lift-ren (ρ₂ ∘ ρ₁)
lift-ren-comp _  _  bound    = refl
lift-ren-comp _  _  (free _) = refl

lift-ren-cong :
  {V W : Set} {ρ₁ ρ₂ : V → W} →
  ρ₁ ≗ ρ₂ →
  lift-ren ρ₁ ≗ lift-ren ρ₂
lift-ren-cong _   bound    = refl
lift-ren-cong ext (free x) = cong free (ext x)

-- Exact 12-form `pen-kernel` term AST over open context variables V.
-- Globals are anonymous Nat ordinals (zero target names).
data KTm (V : Set) : Set where
  k-sort    : Nat → KTm V
  k-var     : V → KTm V
  k-global  : Nat → KTm V
  k-pi      : KTm V → KTm (Lift V) → KTm V
  k-sigma   : KTm V → KTm (Lift V) → KTm V
  k-lam     : KTm V → KTm (Lift V) → KTm V
  k-app     : KTm V → KTm V → KTm V
  k-pair    : KTm V → KTm V → KTm V → KTm V
  k-fst     : KTm V → KTm V
  k-snd     : KTm V → KTm V
  k-unit-ty : KTm V
  k-unit    : KTm V

------------------------------------------------------------------------
-- 3. Generic renaming and substitution (JG2b2b3a)
------------------------------------------------------------------------

rename : {V W : Set} → (V → W) → KTm V → KTm W
rename ρ (k-sort l)       = k-sort l
rename ρ (k-var x)        = k-var (ρ x)
rename ρ (k-global g)     = k-global g
rename ρ (k-pi A B)       = k-pi (rename ρ A) (rename (lift-ren ρ) B)
rename ρ (k-sigma A B)    = k-sigma (rename ρ A) (rename (lift-ren ρ) B)
rename ρ (k-lam A b)      = k-lam (rename ρ A) (rename (lift-ren ρ) b)
rename ρ (k-app f a)      = k-app (rename ρ f) (rename ρ a)
rename ρ (k-pair T a b)   = k-pair (rename ρ T) (rename ρ a) (rename ρ b)
rename ρ (k-fst p)        = k-fst (rename ρ p)
rename ρ (k-snd p)        = k-snd (rename ρ p)
rename ρ k-unit-ty        = k-unit-ty
rename ρ k-unit           = k-unit

-- Simultaneous substitution σ : V → KTm W (JG2b2b1 orientation:
-- images live in domain context W and replace declarations of codomain V).
Sub : Set → Set → Set
Sub V W = V → KTm W

id-sub : {V : Set} → Sub V V
id-sub = k-var

lift-sub : {V W : Set} → Sub V W → Sub (Lift V) (Lift W)
lift-sub σ bound    = k-var bound
lift-sub σ (free x) = rename free (σ x)

subst : {V W : Set} → Sub V W → KTm V → KTm W
subst σ (k-sort l)     = k-sort l
subst σ (k-var x)      = σ x
subst σ (k-global g)   = k-global g
subst σ (k-pi A B)     = k-pi (subst σ A) (subst (lift-sub σ) B)
subst σ (k-sigma A B)  = k-sigma (subst σ A) (subst (lift-sub σ) B)
subst σ (k-lam A b)    = k-lam (subst σ A) (subst (lift-sub σ) b)
subst σ (k-app f a)    = k-app (subst σ f) (subst σ a)
subst σ (k-pair T a b) = k-pair (subst σ T) (subst σ a) (subst σ b)
subst σ (k-fst p)      = k-fst (subst σ p)
subst σ (k-snd p)      = k-snd (subst σ p)
subst σ k-unit-ty      = k-unit-ty
subst σ k-unit         = k-unit

-- Substitution composition: (τ ∘s σ) replaces V via σ into W, then W via τ into X.
_∘s_ : {U V W : Set} → Sub V W → Sub U V → Sub U W
(τ ∘s σ) x = subst τ (σ x)

-- Renaming laws over all 12 term forms.
rename-cong :
  {V W : Set} {ρ₁ ρ₂ : V → W} →
  ρ₁ ≗ ρ₂ → (t : KTm V) → rename ρ₁ t ≡ rename ρ₂ t
rename-cong _   (k-sort _)     = refl
rename-cong ext (k-var x)      = cong k-var (ext x)
rename-cong _   (k-global _)   = refl
rename-cong ext (k-pi A B)     =
  cong₂ k-pi (rename-cong ext A) (rename-cong (lift-ren-cong ext) B)
rename-cong ext (k-sigma A B)  =
  cong₂ k-sigma (rename-cong ext A) (rename-cong (lift-ren-cong ext) B)
rename-cong ext (k-lam A b)    =
  cong₂ k-lam (rename-cong ext A) (rename-cong (lift-ren-cong ext) b)
rename-cong ext (k-app f a)    =
  cong₂ k-app (rename-cong ext f) (rename-cong ext a)
rename-cong ext (k-pair T a b) =
  cong₃ k-pair (rename-cong ext T) (rename-cong ext a) (rename-cong ext b)
rename-cong ext (k-fst p)      = cong k-fst (rename-cong ext p)
rename-cong ext (k-snd p)      = cong k-snd (rename-cong ext p)
rename-cong _   k-unit-ty      = refl
rename-cong _   k-unit         = refl

rename-id : {V : Set} (t : KTm V) → rename id t ≡ t
rename-id (k-sort _)     = refl
rename-id (k-var _)      = refl
rename-id (k-global _)   = refl
rename-id (k-pi A B)     =
  cong₂ k-pi (rename-id A) (trans (rename-cong lift-ren-id B) (rename-id B))
rename-id (k-sigma A B)  =
  cong₂ k-sigma (rename-id A) (trans (rename-cong lift-ren-id B) (rename-id B))
rename-id (k-lam A b)    =
  cong₂ k-lam (rename-id A) (trans (rename-cong lift-ren-id b) (rename-id b))
rename-id (k-app f a)    = cong₂ k-app (rename-id f) (rename-id a)
rename-id (k-pair T a b) = cong₃ k-pair (rename-id T) (rename-id a) (rename-id b)
rename-id (k-fst p)      = cong k-fst (rename-id p)
rename-id (k-snd p)      = cong k-snd (rename-id p)
rename-id k-unit-ty      = refl
rename-id k-unit         = refl

rename-comp :
  {U V W : Set} (ρ₂ : V → W) (ρ₁ : U → V) (t : KTm U) →
  rename ρ₂ (rename ρ₁ t) ≡ rename (ρ₂ ∘ ρ₁) t
rename-comp _  _  (k-sort _)     = refl
rename-comp _  _  (k-var _)      = refl
rename-comp _  _  (k-global _)   = refl
rename-comp ρ₂ ρ₁ (k-pi A B)     =
  cong₂ k-pi (rename-comp ρ₂ ρ₁ A)
    (trans (rename-comp (lift-ren ρ₂) (lift-ren ρ₁) B)
           (rename-cong (lift-ren-comp ρ₂ ρ₁) B))
rename-comp ρ₂ ρ₁ (k-sigma A B)  =
  cong₂ k-sigma (rename-comp ρ₂ ρ₁ A)
    (trans (rename-comp (lift-ren ρ₂) (lift-ren ρ₁) B)
           (rename-cong (lift-ren-comp ρ₂ ρ₁) B))
rename-comp ρ₂ ρ₁ (k-lam A b)    =
  cong₂ k-lam (rename-comp ρ₂ ρ₁ A)
    (trans (rename-comp (lift-ren ρ₂) (lift-ren ρ₁) b)
           (rename-cong (lift-ren-comp ρ₂ ρ₁) b))
rename-comp ρ₂ ρ₁ (k-app f a)    =
  cong₂ k-app (rename-comp ρ₂ ρ₁ f) (rename-comp ρ₂ ρ₁ a)
rename-comp ρ₂ ρ₁ (k-pair T a b) =
  cong₃ k-pair (rename-comp ρ₂ ρ₁ T) (rename-comp ρ₂ ρ₁ a) (rename-comp ρ₂ ρ₁ b)
rename-comp ρ₂ ρ₁ (k-fst p)      = cong k-fst (rename-comp ρ₂ ρ₁ p)
rename-comp ρ₂ ρ₁ (k-snd p)      = cong k-snd (rename-comp ρ₂ ρ₁ p)
rename-comp _  _  k-unit-ty      = refl
rename-comp _  _  k-unit         = refl

-- Substitution laws over all 12 term forms.
lift-sub-cong :
  {V W : Set} {σ₁ σ₂ : Sub V W} →
  σ₁ ≗ σ₂ → lift-sub σ₁ ≗ lift-sub σ₂
lift-sub-cong _   bound    = refl
lift-sub-cong ext (free x) = cong (rename free) (ext x)

subst-cong :
  {V W : Set} {σ₁ σ₂ : Sub V W} →
  σ₁ ≗ σ₂ → (t : KTm V) → subst σ₁ t ≡ subst σ₂ t
subst-cong _   (k-sort _)     = refl
subst-cong ext (k-var x)      = ext x
subst-cong _   (k-global _)   = refl
subst-cong ext (k-pi A B)     =
  cong₂ k-pi (subst-cong ext A) (subst-cong (lift-sub-cong ext) B)
subst-cong ext (k-sigma A B)  =
  cong₂ k-sigma (subst-cong ext A) (subst-cong (lift-sub-cong ext) B)
subst-cong ext (k-lam A b)    =
  cong₂ k-lam (subst-cong ext A) (subst-cong (lift-sub-cong ext) b)
subst-cong ext (k-app f a)    =
  cong₂ k-app (subst-cong ext f) (subst-cong ext a)
subst-cong ext (k-pair T a b) =
  cong₃ k-pair (subst-cong ext T) (subst-cong ext a) (subst-cong ext b)
subst-cong ext (k-fst p)      = cong k-fst (subst-cong ext p)
subst-cong ext (k-snd p)      = cong k-snd (subst-cong ext p)
subst-cong _   k-unit-ty      = refl
subst-cong _   k-unit         = refl

lift-sub-id : {V : Set} → lift-sub (id-sub {V}) ≗ id-sub
lift-sub-id bound    = refl
lift-sub-id (free _) = refl

-- Generic Identity Law (JG2b2b3a).
subst-id : {V : Set} (t : KTm V) → subst id-sub t ≡ t
subst-id (k-sort _)     = refl
subst-id (k-var _)      = refl
subst-id (k-global _)   = refl
subst-id (k-pi A B)     =
  cong₂ k-pi (subst-id A) (trans (subst-cong lift-sub-id B) (subst-id B))
subst-id (k-sigma A B)  =
  cong₂ k-sigma (subst-id A) (trans (subst-cong lift-sub-id B) (subst-id B))
subst-id (k-lam A b)    =
  cong₂ k-lam (subst-id A) (trans (subst-cong lift-sub-id b) (subst-id b))
subst-id (k-app f a)    = cong₂ k-app (subst-id f) (subst-id a)
subst-id (k-pair T a b) = cong₃ k-pair (subst-id T) (subst-id a) (subst-id b)
subst-id (k-fst p)      = cong k-fst (subst-id p)
subst-id (k-snd p)      = cong k-snd (subst-id p)
subst-id k-unit-ty      = refl
subst-id k-unit         = refl

-- Interaction between renaming and substitution.
lift-sub-ren :
  {U V W : Set} (σ : Sub V W) (ρ : U → V) →
  (lift-sub σ ∘ lift-ren ρ) ≗ lift-sub (σ ∘ ρ)
lift-sub-ren _ _ bound    = refl
lift-sub-ren _ _ (free _) = refl

subst-rename-fusion :
  {U V W : Set} (σ : Sub V W) (ρ : U → V) (t : KTm U) →
  subst σ (rename ρ t) ≡ subst (σ ∘ ρ) t
subst-rename-fusion _ _ (k-sort _)     = refl
subst-rename-fusion _ _ (k-var _)      = refl
subst-rename-fusion _ _ (k-global _)   = refl
subst-rename-fusion σ ρ (k-pi A B)     =
  cong₂ k-pi (subst-rename-fusion σ ρ A)
    (trans (subst-rename-fusion (lift-sub σ) (lift-ren ρ) B)
           (subst-cong (lift-sub-ren σ ρ) B))
subst-rename-fusion σ ρ (k-sigma A B)  =
  cong₂ k-sigma (subst-rename-fusion σ ρ A)
    (trans (subst-rename-fusion (lift-sub σ) (lift-ren ρ) B)
           (subst-cong (lift-sub-ren σ ρ) B))
subst-rename-fusion σ ρ (k-lam A b)    =
  cong₂ k-lam (subst-rename-fusion σ ρ A)
    (trans (subst-rename-fusion (lift-sub σ) (lift-ren ρ) b)
           (subst-cong (lift-sub-ren σ ρ) b))
subst-rename-fusion σ ρ (k-app f a)    =
  cong₂ k-app (subst-rename-fusion σ ρ f) (subst-rename-fusion σ ρ a)
subst-rename-fusion σ ρ (k-pair T a b) =
  cong₃ k-pair (subst-rename-fusion σ ρ T)
    (subst-rename-fusion σ ρ a) (subst-rename-fusion σ ρ b)
subst-rename-fusion σ ρ (k-fst p)      = cong k-fst (subst-rename-fusion σ ρ p)
subst-rename-fusion σ ρ (k-snd p)      = cong k-snd (subst-rename-fusion σ ρ p)
subst-rename-fusion _ _ k-unit-ty      = refl
subst-rename-fusion _ _ k-unit         = refl

lift-ren-sub :
  {U V W : Set} (ρ : V → W) (σ : Sub U V) →
  (rename (lift-ren ρ) ∘ lift-sub σ) ≗ lift-sub (rename ρ ∘ σ)
lift-ren-sub _ _ bound    = refl
lift-ren-sub ρ σ (free x) =
  trans (rename-comp (lift-ren ρ) free (σ x))
        (sym (rename-comp free ρ (σ x)))

rename-subst-fusion :
  {U V W : Set} (ρ : V → W) (σ : Sub U V) (t : KTm U) →
  rename ρ (subst σ t) ≡ subst (rename ρ ∘ σ) t
rename-subst-fusion _ _ (k-sort _)     = refl
rename-subst-fusion _ _ (k-var _)      = refl
rename-subst-fusion _ _ (k-global _)   = refl
rename-subst-fusion ρ σ (k-pi A B)     =
  cong₂ k-pi (rename-subst-fusion ρ σ A)
    (trans (rename-subst-fusion (lift-ren ρ) (lift-sub σ) B)
           (subst-cong (lift-ren-sub ρ σ) B))
rename-subst-fusion ρ σ (k-sigma A B)  =
  cong₂ k-sigma (rename-subst-fusion ρ σ A)
    (trans (rename-subst-fusion (lift-ren ρ) (lift-sub σ) B)
           (subst-cong (lift-ren-sub ρ σ) B))
rename-subst-fusion ρ σ (k-lam A b)    =
  cong₂ k-lam (rename-subst-fusion ρ σ A)
    (trans (rename-subst-fusion (lift-ren ρ) (lift-sub σ) b)
           (subst-cong (lift-ren-sub ρ σ) b))
rename-subst-fusion ρ σ (k-app f a)    =
  cong₂ k-app (rename-subst-fusion ρ σ f) (rename-subst-fusion ρ σ a)
rename-subst-fusion ρ σ (k-pair T a b) =
  cong₃ k-pair (rename-subst-fusion ρ σ T)
    (rename-subst-fusion ρ σ a) (rename-subst-fusion ρ σ b)
rename-subst-fusion ρ σ (k-fst p)      = cong k-fst (rename-subst-fusion ρ σ p)
rename-subst-fusion ρ σ (k-snd p)      = cong k-snd (rename-subst-fusion ρ σ p)
rename-subst-fusion _ _ k-unit-ty      = refl
rename-subst-fusion _ _ k-unit         = refl

-- Generic Binder-Lift Composition Law (JG2b2b3a).
lift-sub-comp :
  {U V W : Set} (τ : Sub V W) (σ : Sub U V) →
  (lift-sub τ ∘s lift-sub σ) ≗ lift-sub (τ ∘s σ)
lift-sub-comp _ _ bound    = refl
lift-sub-comp τ σ (free x) =
  trans (subst-rename-fusion (lift-sub τ) free (σ x))
        (sym (rename-subst-fusion free τ (σ x)))

-- Generic Substitution Composition Law (JG2b2b3a).
subst-comp :
  {U V W : Set} (τ : Sub V W) (σ : Sub U V) (t : KTm U) →
  subst τ (subst σ t) ≡ subst (τ ∘s σ) t
subst-comp _ _ (k-sort _)     = refl
subst-comp _ _ (k-var _)      = refl
subst-comp _ _ (k-global _)   = refl
subst-comp τ σ (k-pi A B)     =
  cong₂ k-pi (subst-comp τ σ A)
    (trans (subst-comp (lift-sub τ) (lift-sub σ) B)
           (subst-cong (lift-sub-comp τ σ) B))
subst-comp τ σ (k-sigma A B)  =
  cong₂ k-sigma (subst-comp τ σ A)
    (trans (subst-comp (lift-sub τ) (lift-sub σ) B)
           (subst-cong (lift-sub-comp τ σ) B))
subst-comp τ σ (k-lam A b)    =
  cong₂ k-lam (subst-comp τ σ A)
    (trans (subst-comp (lift-sub τ) (lift-sub σ) b)
           (subst-cong (lift-sub-comp τ σ) b))
subst-comp τ σ (k-app f a)    =
  cong₂ k-app (subst-comp τ σ f) (subst-comp τ σ a)
subst-comp τ σ (k-pair T a b) =
  cong₃ k-pair (subst-comp τ σ T) (subst-comp τ σ a) (subst-comp τ σ b)
subst-comp τ σ (k-fst p)      = cong k-fst (subst-comp τ σ p)
subst-comp τ σ (k-snd p)      = cong k-snd (subst-comp τ σ p)
subst-comp _ _ k-unit-ty      = refl
subst-comp _ _ k-unit         = refl

-- Category laws for simultaneous substitutions.
sub-id-left : {V W : Set} (σ : Sub V W) → (id-sub ∘s σ) ≗ σ
sub-id-left σ x = subst-id (σ x)

sub-id-right : {V W : Set} (σ : Sub V W) → (σ ∘s id-sub) ≗ σ
sub-id-right σ x = refl

sub-assoc :
  {T U V W : Set} (υ : Sub V W) (τ : Sub U V) (σ : Sub T U) →
  ((υ ∘s τ) ∘s σ) ≗ (υ ∘s (τ ∘s σ))
sub-assoc υ τ σ x = sym (subst-comp υ τ (σ x))

-- Renaming embeds into substitution (`rename ρ t ≡ subst (k-var ∘ ρ) t`).
rename-as-subst :
  {V W : Set} (ρ : V → W) (t : KTm V) →
  rename ρ t ≡ subst (k-var ∘ ρ) t
rename-as-subst ρ t =
  trans (sym (subst-id (rename ρ t))) (subst-rename-fusion id-sub ρ t)

------------------------------------------------------------------------
-- 4. Dependent telescopes and iterated binder lifts (QG2-O2b ABI)
------------------------------------------------------------------------

-- Iterated context extension by n dependent binders.
LiftN : Nat → Set → Set
LiftN zero    V = V
LiftN (suc n) V = LiftN n (Lift V)

liftN-ren : (n : Nat) {V W : Set} → (V → W) → LiftN n V → LiftN n W
liftN-ren zero    ρ = ρ
liftN-ren (suc n) ρ = liftN-ren n (lift-ren ρ)

liftN-sub : (n : Nat) {V W : Set} → Sub V W → Sub (LiftN n V) (LiftN n W)
liftN-sub zero    σ = σ
liftN-sub (suc n) σ = liftN-sub n (lift-sub σ)

liftN-sub-cong :
  (n : Nat) {V W : Set} {σ₁ σ₂ : Sub V W} →
  σ₁ ≗ σ₂ → liftN-sub n σ₁ ≗ liftN-sub n σ₂
liftN-sub-cong zero    ext = ext
liftN-sub-cong (suc n) ext = liftN-sub-cong n (lift-sub-cong ext)

liftN-sub-id : (n : Nat) {V : Set} → liftN-sub n (id-sub {V}) ≗ id-sub
liftN-sub-id zero    x = refl
liftN-sub-id (suc n) x =
  trans (liftN-sub-cong n lift-sub-id x) (liftN-sub-id n x)

liftN-sub-comp :
  (n : Nat) {U V W : Set} (τ : Sub V W) (σ : Sub U V) →
  (liftN-sub n τ ∘s liftN-sub n σ) ≗ liftN-sub n (τ ∘s σ)
liftN-sub-comp zero    τ σ x = refl
liftN-sub-comp (suc n) τ σ x =
  trans (liftN-sub-comp n (lift-sub τ) (lift-sub σ) x)
        (liftN-sub-cong n (lift-sub-comp τ σ) x)

-- Oldest-first dependent telescope of length n over V (A2-O `Tel_Sigma(Gamma)`).
data Tel (V : Set) : Nat → Set where
  tnil  : Tel V zero
  tcons : {n : Nat} → KTm V → Tel (Lift V) n → Tel V (suc n)

subst-tel : {V W : Set} {n : Nat} → Sub V W → Tel V n → Tel W n
subst-tel σ tnil        = tnil
subst-tel σ (tcons A T) = tcons (subst σ A) (subst-tel (lift-sub σ) T)

rename-tel : {V W : Set} {n : Nat} → (V → W) → Tel V n → Tel W n
rename-tel ρ tnil        = tnil
rename-tel ρ (tcons A T) = tcons (rename ρ A) (rename-tel (lift-ren ρ) T)

subst-tel-cong :
  {V W : Set} {n : Nat} {σ₁ σ₂ : Sub V W} →
  σ₁ ≗ σ₂ → (T : Tel V n) → subst-tel σ₁ T ≡ subst-tel σ₂ T
subst-tel-cong _   tnil        = refl
subst-tel-cong ext (tcons A T) =
  cong₂ tcons (subst-cong ext A) (subst-tel-cong (lift-sub-cong ext) T)

subst-tel-id : {V : Set} {n : Nat} (T : Tel V n) → subst-tel id-sub T ≡ T
subst-tel-id tnil        = refl
subst-tel-id (tcons A T) =
  cong₂ tcons (subst-id A)
    (trans (subst-tel-cong lift-sub-id T) (subst-tel-id T))

subst-tel-comp :
  {U V W : Set} {n : Nat} (τ : Sub V W) (σ : Sub U V) (T : Tel U n) →
  subst-tel τ (subst-tel σ T) ≡ subst-tel (τ ∘s σ) T
subst-tel-comp _ _ tnil        = refl
subst-tel-comp τ σ (tcons A T) =
  cong₂ tcons (subst-comp τ σ A)
    (trans (subst-tel-comp (lift-sub τ) (lift-sub σ) T)
           (subst-tel-cong (lift-sub-comp τ σ) T))

-- QG2-O2b operation-row view (Section 10.6.1): Particular | Composition | IteratedLift.
data QG2O2bOperationRow (V W : Set) : Set₁ where
  op-particular    : Sub V W → QG2O2bOperationRow V W
  op-composition   : (M : Set) → Sub M W → Sub V M → QG2O2bOperationRow V W
  op-iterated-lift : (n : Nat) → Sub V W → QG2O2bOperationRow V W

-- Normalized substitution result of a QG2-O2b operation row (no caller branch).
eval-o2b-row :
  {V W : Set} →
  (row : QG2O2bOperationRow V W) →
  KTm V → KTm W
eval-o2b-row (op-particular σ)     t = subst σ t
eval-o2b-row (op-composition _ τ σ) t = subst (τ ∘s σ) t
eval-o2b-row (op-iterated-lift _ σ) t = subst σ t

o2b-composition-sound :
  {U V W : Set} (τ : Sub V W) (σ : Sub U V) (t : KTm U) →
  subst τ (subst σ t) ≡ eval-o2b-row (op-composition V τ σ) t
o2b-composition-sound τ σ t = subst-comp τ σ t

------------------------------------------------------------------------
-- 5. Nine-sort ordinary A2-O carriers and all nine functor laws (JG2b2b3b)
------------------------------------------------------------------------

-- Equation contract triple (lhs, rhs, ty) over V (preserves universal-property
-- equations for JG3 interface-fidelity / Quotient-Compatibility).
record EqContract (V : Set) : Set where
  constructor eq-contract
  field
    lhs : KTm V
    rhs : KTm V
    ty  : KTm V

subst-eq : {V W : Set} → Sub V W → EqContract V → EqContract W
subst-eq σ (eq-contract l r t) = eq-contract (subst σ l) (subst σ r) (subst σ t)

rename-eq : {V W : Set} → (V → W) → EqContract V → EqContract W
rename-eq ρ (eq-contract l r t) = eq-contract (rename ρ l) (rename ρ r) (rename ρ t)

subst-eq-cong :
  {V W : Set} {σ₁ σ₂ : Sub V W} →
  σ₁ ≗ σ₂ → (e : EqContract V) → subst-eq σ₁ e ≡ subst-eq σ₂ e
subst-eq-cong ext (eq-contract l r t) =
  cong₃ eq-contract (subst-cong ext l) (subst-cong ext r) (subst-cong ext t)

subst-eq-id : {V : Set} (e : EqContract V) → subst-eq id-sub e ≡ e
subst-eq-id (eq-contract l r t) =
  cong₃ eq-contract (subst-id l) (subst-id r) (subst-id t)

subst-eq-comp :
  {U V W : Set} (τ : Sub V W) (σ : Sub U V) (e : EqContract U) →
  subst-eq τ (subst-eq σ e) ≡ subst-eq (τ ∘s σ) e
subst-eq-comp τ σ (eq-contract l r t) =
  cong₃ eq-contract (subst-comp τ σ l) (subst-comp τ σ r) (subst-comp τ σ t)

-- Sort 1: PublicContext[V] = singleton displayed fibre {Here(V)}.
record PublicContext (V : Set) : Set where
  constructor here-ctx

reindex-ctx : {V W : Set} → Sub V W → PublicContext V → PublicContext W
reindex-ctx _ here-ctx = here-ctx

functor-ctx-id : {V : Set} (c : PublicContext V) → reindex-ctx id-sub c ≡ c
functor-ctx-id here-ctx = refl

functor-ctx-comp :
  {U V W : Set} (τ : Sub V W) (σ : Sub U V) (c : PublicContext U) →
  reindex-ctx τ (reindex-ctx σ c) ≡ reindex-ctx (τ ∘s σ) c
functor-ctx-comp _ _ here-ctx = refl

-- Sort 2: PublicInterface[V] = finite telescope Tel V n.
record PublicInterface (V : Set) : Set where
  constructor pub-iface
  field
    arity : Nat
    tel   : Tel V arity

reindex-iface : {V W : Set} → Sub V W → PublicInterface V → PublicInterface W
reindex-iface σ (pub-iface n T) = pub-iface n (subst-tel σ T)

functor-iface-id :
  {V : Set} (I : PublicInterface V) → reindex-iface id-sub I ≡ I
functor-iface-id (pub-iface n T) = cong (pub-iface n) (subst-tel-id T)

functor-iface-comp :
  {U V W : Set} (τ : Sub V W) (σ : Sub U V) (I : PublicInterface U) →
  reindex-iface τ (reindex-iface σ I) ≡ reindex-iface (τ ∘s σ) I
functor-iface-comp τ σ (pub-iface n T) =
  cong (pub-iface n) (subst-tel-comp τ σ T)

-- Sort 3: InterfaceFamily[V] = (A : Tel V m, B : Tel (LiftN m V) n).
record InterfaceFamily (V : Set) : Set where
  constructor iface-fam
  field
    dom-arity : Nat
    cod-arity : Nat
    dom-tel   : Tel V dom-arity
    cod-tel   : Tel (LiftN dom-arity V) cod-arity

reindex-fam : {V W : Set} → Sub V W → InterfaceFamily V → InterfaceFamily W
reindex-fam σ (iface-fam m n A B) =
  iface-fam m n (subst-tel σ A) (subst-tel (liftN-sub m σ) B)

functor-fam-id :
  {V : Set} (F : InterfaceFamily V) → reindex-fam id-sub F ≡ F
functor-fam-id (iface-fam m n A B) =
  cong₂ (iface-fam m n) (subst-tel-id A)
    (trans (subst-tel-cong (liftN-sub-id m) B) (subst-tel-id B))

functor-fam-comp :
  {U V W : Set} (τ : Sub V W) (σ : Sub U V) (F : InterfaceFamily U) →
  reindex-fam τ (reindex-fam σ F) ≡ reindex-fam (τ ∘s σ) F
functor-fam-comp τ σ (iface-fam m n A B) =
  cong₂ (iface-fam m n) (subst-tel-comp τ σ A)
    (trans (subst-tel-comp (liftN-sub m τ) (liftN-sub m σ) B)
           (subst-tel-cong (liftN-sub-comp m τ σ) B))

-- Sort 4: Substitution[V, W] = Sub V W (contravariant in codomain / covariant in domain).
functor-sub-id-pre : {V W : Set} (θ : Sub V W) → (id-sub ∘s θ) ≗ θ
functor-sub-id-pre = sub-id-left

functor-sub-comp-pre :
  {T U V W : Set} (υ : Sub V W) (τ : Sub U V) (θ : Sub T U) →
  (υ ∘s (τ ∘s θ)) ≗ ((υ ∘s τ) ∘s θ)
functor-sub-comp-pre υ τ θ x = subst-comp υ τ (θ x)

-- Sort 5: ComparisonWitness[V] = equal normalized telescopes A ≡ B.
record ComparisonWitness (V : Set) : Set where
  constructor cmp-wit
  field
    arity : Nat
    left  : Tel V arity
    right : Tel V arity
    equal : left ≡ right

reindex-cmp :
  {V W : Set} → Sub V W → ComparisonWitness V → ComparisonWitness W
reindex-cmp σ (cmp-wit n A B eq) =
  cmp-wit n (subst-tel σ A) (subst-tel σ B) (cong (subst-tel σ) eq)

functor-cmp-id :
  {V : Set} (C : ComparisonWitness V) → reindex-cmp id-sub C ≡ C
functor-cmp-id {V = V} (cmp-wit n A .A refl) =
  subst-eq-refl-helper n A (subst-tel-id A)
  where
    subst-eq-refl-helper :
      (m : Nat) (T : Tel V m) {T′ : Tel V m} (p : T′ ≡ T) →
      cmp-wit m T′ T′ refl ≡ cmp-wit m T T refl
    subst-eq-refl-helper _ _ refl = refl

functor-cmp-comp :
  {U V W : Set} (τ : Sub V W) (σ : Sub U V) (C : ComparisonWitness U) →
  reindex-cmp τ (reindex-cmp σ C) ≡ reindex-cmp (τ ∘s σ) C
functor-cmp-comp {W = W} τ σ (cmp-wit n A .A refl) =
  helper n (subst-tel-comp τ σ A)
  where
    helper :
      (m : Nat) {T₁ T₂ : Tel W m} (p : T₁ ≡ T₂) →
      cmp-wit m T₁ T₁ refl ≡ cmp-wit m T₂ T₂ refl
    helper _ refl = refl

-- Sort 6: SealedPublicGrammar[V] = opaque exports + list of operation signatures.
record OpSig (V : Set) : Set where
  constructor op-sig
  field
    param-arity : Nat
    res-arity   : Nat
    params      : Tel V param-arity
    results     : Tel (LiftN param-arity V) res-arity

reindex-op-sig : {V W : Set} → Sub V W → OpSig V → OpSig W
reindex-op-sig σ (op-sig m n P R) =
  op-sig m n (subst-tel σ P) (subst-tel (liftN-sub m σ) R)

reindex-op-sig-cong :
  {V W : Set} {σ₁ σ₂ : Sub V W} →
  σ₁ ≗ σ₂ → (s : OpSig V) → reindex-op-sig σ₁ s ≡ reindex-op-sig σ₂ s
reindex-op-sig-cong ext (op-sig m n P R) =
  cong₂ (op-sig m n) (subst-tel-cong ext P)
    (subst-tel-cong (liftN-sub-cong m ext) R)

reindex-op-sig-id : {V : Set} (s : OpSig V) → reindex-op-sig id-sub s ≡ s
reindex-op-sig-id (op-sig m n P R) =
  cong₂ (op-sig m n) (subst-tel-id P)
    (trans (subst-tel-cong (liftN-sub-id m) R) (subst-tel-id R))

reindex-op-sig-comp :
  {U V W : Set} (τ : Sub V W) (σ : Sub U V) (s : OpSig U) →
  reindex-op-sig τ (reindex-op-sig σ s) ≡ reindex-op-sig (τ ∘s σ) s
reindex-op-sig-comp τ σ (op-sig m n P R) =
  cong₂ (op-sig m n) (subst-tel-comp τ σ P)
    (trans (subst-tel-comp (liftN-sub m τ) (liftN-sub m σ) R)
           (subst-tel-cong (liftN-sub-comp m τ σ) R))

record SealedPublicGrammar (V : Set) : Set where
  constructor sealed-grammar
  field
    export-arity : Nat
    exports      : Tel V export-arity
    ops          : List (OpSig (LiftN export-arity V))

reindex-grammar :
  {V W : Set} → Sub V W → SealedPublicGrammar V → SealedPublicGrammar W
reindex-grammar σ (sealed-grammar e E ops) =
  sealed-grammar e (subst-tel σ E) (map-list (reindex-op-sig (liftN-sub e σ)) ops)

functor-grammar-id :
  {V : Set} (G : SealedPublicGrammar V) → reindex-grammar id-sub G ≡ G
functor-grammar-id (sealed-grammar e E ops) =
  cong₂ (sealed-grammar e) (subst-tel-id E)
    (trans (map-list-ext (λ s → trans (reindex-op-sig-cong (liftN-sub-id e) s)
                                      (reindex-op-sig-id s)) ops)
           (map-list-id ops))

functor-grammar-comp :
  {U V W : Set} (τ : Sub V W) (σ : Sub U V) (G : SealedPublicGrammar U) →
  reindex-grammar τ (reindex-grammar σ G) ≡ reindex-grammar (τ ∘s σ) G
functor-grammar-comp τ σ (sealed-grammar e E ops) =
  cong₂ (sealed-grammar e) (subst-tel-comp τ σ E)
    (trans (map-list-comp (reindex-op-sig (liftN-sub e τ))
                          (reindex-op-sig (liftN-sub e σ)) ops)
           (map-list-ext (λ s → trans (reindex-op-sig-comp (liftN-sub e τ) (liftN-sub e σ) s)
                                      (reindex-op-sig-cong (liftN-sub-comp e τ σ) s)) ops))

-- Sort 7: DemandScheme[V] = positive trigger telescope + demanded ports + contracts.
record DemandScheme (V : Set) : Set where
  constructor demand-scheme
  field
    trigger-arity : Nat
    port-arity    : Nat
    trigger       : Tel V trigger-arity
    demanded      : Tel (LiftN trigger-arity V) port-arity
    contracts     : List (EqContract (LiftN port-arity (LiftN trigger-arity V)))

reindex-scheme : {V W : Set} → Sub V W → DemandScheme V → DemandScheme W
reindex-scheme σ (demand-scheme t p X Q C) =
  demand-scheme t p
    (subst-tel σ X)
    (subst-tel (liftN-sub t σ) Q)
    (map-list (subst-eq (liftN-sub p (liftN-sub t σ))) C)

functor-scheme-id :
  {V : Set} (S : DemandScheme V) → reindex-scheme id-sub S ≡ S
functor-scheme-id (demand-scheme t p X Q C) =
  cong₃ (demand-scheme t p)
    (subst-tel-id X)
    (trans (subst-tel-cong (liftN-sub-id t) Q) (subst-tel-id Q))
    (trans (map-list-ext
              (λ c → trans (subst-eq-cong
                              (λ x → trans (liftN-sub-cong p (liftN-sub-id t) x)
                                           (liftN-sub-id p x)) c)
                           (subst-eq-id c)) C)
           (map-list-id C))

functor-scheme-comp :
  {U V W : Set} (τ : Sub V W) (σ : Sub U V) (S : DemandScheme U) →
  reindex-scheme τ (reindex-scheme σ S) ≡ reindex-scheme (τ ∘s σ) S
functor-scheme-comp τ σ (demand-scheme t p X Q C) =
  cong₃ (demand-scheme t p)
    (subst-tel-comp τ σ X)
    (trans (subst-tel-comp (liftN-sub t τ) (liftN-sub t σ) Q)
           (subst-tel-cong (liftN-sub-comp t τ σ) Q))
    (trans (map-list-comp (subst-eq (liftN-sub p (liftN-sub t τ)))
                          (subst-eq (liftN-sub p (liftN-sub t σ))) C)
           (map-list-ext
              (λ c → trans (subst-eq-comp (liftN-sub p (liftN-sub t τ))
                                          (liftN-sub p (liftN-sub t σ)) c)
                           (subst-eq-cong
                              (λ x → trans (liftN-sub-comp p (liftN-sub t τ) (liftN-sub t σ) x)
                                           (liftN-sub-cong p (liftN-sub-comp t τ σ) x)) c)) C))

-- Sort 8: LiveDemand[V] = specialized demanded telescope + specialized contracts.
record LiveDemand (V : Set) : Set where
  constructor live-demand
  field
    port-arity : Nat
    demanded   : Tel V port-arity
    contracts  : List (EqContract (LiftN port-arity V))

reindex-live : {V W : Set} → Sub V W → LiveDemand V → LiveDemand W
reindex-live σ (live-demand p Q C) =
  live-demand p (subst-tel σ Q) (map-list (subst-eq (liftN-sub p σ)) C)

functor-live-id :
  {V : Set} (L : LiveDemand V) → reindex-live id-sub L ≡ L
functor-live-id (live-demand p Q C) =
  cong₂ (live-demand p) (subst-tel-id Q)
    (trans (map-list-ext (λ c → trans (subst-eq-cong (liftN-sub-id p) c)
                                      (subst-eq-id c)) C)
           (map-list-id C))

functor-live-comp :
  {U V W : Set} (τ : Sub V W) (σ : Sub U V) (L : LiveDemand U) →
  reindex-live τ (reindex-live σ L) ≡ reindex-live (τ ∘s σ) L
functor-live-comp τ σ (live-demand p Q C) =
  cong₂ (live-demand p) (subst-tel-comp τ σ Q)
    (trans (map-list-comp (subst-eq (liftN-sub p τ)) (subst-eq (liftN-sub p σ)) C)
           (map-list-ext (λ c → trans (subst-eq-comp (liftN-sub p τ) (liftN-sub p σ) c)
                                      (subst-eq-cong (liftN-sub-comp p τ σ) c)) C))

-- Sort 9: Discharge[V] = dependent section terms + verified equation contracts.
record Discharge (V : Set) : Set where
  constructor discharge-data
  field
    fillers   : List (KTm V)
    contracts : List (EqContract V)

reindex-discharge : {V W : Set} → Sub V W → Discharge V → Discharge W
reindex-discharge σ (discharge-data fs cs) =
  discharge-data (map-list (subst σ) fs) (map-list (subst-eq σ) cs)

functor-discharge-id :
  {V : Set} (D : Discharge V) → reindex-discharge id-sub D ≡ D
functor-discharge-id (discharge-data fs cs) =
  cong₂ discharge-data
    (trans (map-list-ext subst-id fs) (map-list-id fs))
    (trans (map-list-ext subst-eq-id cs) (map-list-id cs))

functor-discharge-comp :
  {U V W : Set} (τ : Sub V W) (σ : Sub U V) (D : Discharge U) →
  reindex-discharge τ (reindex-discharge σ D) ≡ reindex-discharge (τ ∘s σ) D
functor-discharge-comp τ σ (discharge-data fs cs) =
  cong₂ discharge-data
    (trans (map-list-comp (subst τ) (subst σ) fs)
           (map-list-ext (subst-comp τ σ) fs))
    (trans (map-list-comp (subst-eq τ) (subst-eq σ) cs)
           (map-list-ext (subst-eq-comp τ σ) cs))

------------------------------------------------------------------------
-- 6. Immediate recovery of JG2b2b1 particular finite substitutions
------------------------------------------------------------------------

-- A JG2b2b1 particular open typed substitution `theta : Delta => Gamma`
-- with |Gamma| = m and |Delta| = n is an instance of `Sub (Fin m) (Fin n)`.
ParticularSub : Nat → Nat → Set
ParticularSub m n = Sub (Fin m) (Fin n)

particular-identity-corollary :
  {m : Nat} (t : KTm (Fin m)) → subst (id-sub {Fin m}) t ≡ t
particular-identity-corollary = subst-id

particular-composite-corollary :
  {k m n : Nat} (τ : ParticularSub m n) (σ : ParticularSub k m) (t : KTm (Fin k)) →
  subst τ (subst σ t) ≡ subst (τ ∘s σ) t
particular-composite-corollary = subst-comp

particular-binder-lift-corollary :
  {k m n : Nat} (τ : ParticularSub m n) (σ : ParticularSub k m) →
  (lift-sub τ ∘s lift-sub σ) ≗ lift-sub (τ ∘s σ)
particular-binder-lift-corollary = lift-sub-comp
