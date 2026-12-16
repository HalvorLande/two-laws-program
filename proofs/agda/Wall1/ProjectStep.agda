{-# OPTIONS --safe --without-K #-}

module Wall1.ProjectStep where

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import LawV2.GenericSubstitutionNaturality
open import Wall1.FunIndexBackend using (C; d; F; C-map)
import Wall1.ConsumerSyntax as K
open K using (use; Empty)

-- Reserve global 1 in the extended signature. The old fragment
-- is characterized below by absence of this fresh global.
R : ∀ {V} → KTm V → KTm V → KTm V
R r u = k-app (k-app (k-global 1) r) u

data Step {V : Set} : KTm V → KTm V → Set where
  beta : ∀ {A b a} → Step (k-app (k-lam A b) a) (subst (K.one a) b)
  fstβ : ∀ {T a b} → Step (k-fst (k-pair T a b)) a
  sndβ : ∀ {T a b} → Step (k-snd (k-pair T a b)) b
  compute : ∀ {p m} → Step (use p m k-unit) m
  reset : ∀ {a} → Step (R k-unit a) a
  read : ∀ {A r x y} → Step (R r (C A r x y)) x
  ap₁ : ∀ {f g x} → Step f g → Step (k-app f x) (k-app g x)
  ap₂ : ∀ {f x y} → Step x y → Step (k-app f x) (k-app f y)
  lam₁ : ∀ {a b t} → Step a b → Step (k-lam a t) (k-lam b t)
  lam₂ : ∀ {a t u} → Step t u → Step (k-lam a t) (k-lam a u)
  pi₁ : ∀ {a b t} → Step a b → Step (k-pi a t) (k-pi b t)
  pi₂ : ∀ {a t u} → Step t u → Step (k-pi a t) (k-pi a u)
  sum₁ : ∀ {a b t} → Step a b → Step (k-sigma a t) (k-sigma b t)
  sum₂ : ∀ {a t u} → Step t u → Step (k-sigma a t) (k-sigma a u)
  pair₀ : ∀ {A B a b} → Step A B → Step (k-pair A a b) (k-pair B a b)
  pair₁ : ∀ {A a b t} → Step a b → Step (k-pair A a t) (k-pair A b t)
  pair₂ : ∀ {A a b t} → Step a b → Step (k-pair A t a) (k-pair A t b)
  pr₁ : ∀ {a b} → Step a b → Step (k-fst a) (k-fst b)
  pr₂ : ∀ {a b} → Step a b → Step (k-snd a) (k-snd b)

data Steps {V : Set} (s : KTm V) : KTm V → Set where
  done : Steps s s
  more : ∀ {t u} → Step s t → Steps t u → Steps s u


private variable
  V W : Set
  a b c : KTm V

once : Step a b → Steps a b
once h = more h done

append : Steps a b → Steps b c → Steps a c
append done q = q
append (more p ps) q = more p (append ps q)

inside : {f : KTm V → KTm W} →
  (∀ {a b} → Step a b → Step (f a) (f b)) →
  ∀ {a b} → Steps a b → Steps (f a) (f b)
inside h done = done
inside h (more p ps) = more (h p) (inside h ps)

data SN {V : Set} (t : KTm V) : Set where
  acc : (∀ {u} → Step t u → SN u) → SN t

below : SN a → Step a b → SN b
below (acc f) e = f e

record Join {V : Set} (a b : KTm V) : Set where
  constructor join
  field
    apex : KTm V
    left : Steps a apex
    right : Steps b apex

same : Join a a
same = join _ done done

forward : Steps a b → Join a b
forward h = join _ h done

back : Join a b → Join b a
back (join _ p q) = join _ q p

respect : {f : KTm V → KTm W} →
  (∀ {a b} → Step a b → Step (f a) (f b)) →
  ∀ {a b} → Join a b → Join (f a) (f b)
respect h (join _ p q) = join _ (inside h p) (inside h q)
