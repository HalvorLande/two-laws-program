{-# OPTIONS --safe --without-K #-}

-- Interpret the existing public syntax. A type comparison can change
-- the syntax of its endpoints. Only the class of a type must be
-- invariant. The term component records its entire occurrence tree.
module Wall1.ReadoutTrace where

open import Wall1.ReturnSyntax
open import Agda.Builtin.Equality using (_≡_; refl) public
open import LawV2.SelfContainmentGenerativity public using
  (⊥; ⊤; tt; ¬_; _×_; _,_; cong; sym; trans; subst; ⊥-elim; _⊎_; inl; inr)

data Class : Set where
  universe index fibre object : Class

data Tree : Set where
  high low star bad : Tree
  family : Tree → Tree
  source : Expr → Tree
  branch : Tree → Tree → Tree → Tree

kind : Tree → Class
kind high = universe
kind low = index
kind (family t) = fibre
kind (branch A b t) = kind b
kind _ = object

data Clear : Tree → Set where
  level : Clear high
  unit : Clear low
  pt : Clear star
  pred : ∀ {t} → Clear t → Clear (family t)
  node : ∀ {A b t} → Clear A → Clear b → Clear t → Clear (branch A b t)

-- Sources are allowed only as values of the data family.
-- A Unit method stays a Unit method, and the same for data.
data Good : Class → Tree → Set where
  code : ∀ {t} → Clear t → Good universe t
  seed : Good index star
  leaf : ∀ x → Good fibre (source x)
  use-at : ∀ {k A b t} → Clear A → Good k b → Good index t → Good k (branch A b t)

clean : ∀ {t} → Good index t → Clear t
clean seed = pt
clean (use-at a b t) = node a (clean b) (clean t)

pure : ∀ {t} → Good universe t → Clear t
pure (code p) = p
pure (use-at a b t) = node a (pure b) (clean t)

at-index : ∀ {t} → Good index t → kind t ≡ object
at-index seed = refl
at-index (use-at a b t) = at-index b

at-fibre : ∀ {t} → Good fibre t → kind t ≡ object
at-fibre (leaf _) = refl
at-fibre (use-at a b t) = at-fibre b

-- Every raw slot operation preserves the coarse class of its output
-- on argument lists of equal classes. It can use the complete trees
-- in computing the trace. No linearity hypothesis enters here.
data Same : List Tree → List Tree → Set where
  none : Same [] []
  more : ∀ {a b as bs} → kind a ≡ kind b → Same as bs → Same (a ∷ as) (b ∷ bs)

record Op : Set where
  constructor op
  field
    run : List Tree → Tree
    stable : ∀ {as bs} → Same as bs → kind (run as) ≡ kind (run bs)
open Op public

World = Nat → Op
Env = Nat → Tree

base : Env
base _ = star

tail : Env → Env
tail ρ i = ρ (suc i)

-- A bound Unit variable is traced by a fresh payload-free leaf.
-- This convention is used only for tracing inside motives.
mutual
  val : World → Env → Expr → Tree
  val μ ρ (sort _) = high
  val μ ρ unit-type = low
  val μ ρ point = star
  val μ ρ (local i) = ρ i
  val μ ρ (meta i as) = run (μ i) (vals μ ρ as)
  val μ ρ (elim A b t) = branch (val μ (push star ρ) A) (val μ ρ b) (val μ ρ t)
  val μ ρ _ = bad

  vals : World → Env → List Expr → List Tree
  vals μ ρ [] = []
  vals μ ρ (a ∷ as) = val μ ρ a ∷ vals μ ρ as

Agree : Env → Env → Set
Agree ρ τ = ∀ i → kind (ρ i) ≡ kind (τ i)

extend-agree : ∀ {a b ρ τ} → kind a ≡ kind b → Agree ρ τ → Agree (push a ρ) (push b τ)
extend-agree p h zero = p
extend-agree p h (suc i) = h i

open import Wall1.TransportAnchor using (pi; lam; app; sigma; pair; fst; snd)

mutual
  vary : ∀ μ {ρ τ} → Agree ρ τ → ∀ t → kind (val μ ρ t) ≡ kind (val μ τ t)
  vary μ h (local i) = h i
  vary μ h (meta i as) = stable (μ i) (vary-list μ h as)
  vary μ h (elim A b t) = vary μ h b
  vary μ h (sort _) = refl
  vary μ h (unit-type) = refl
  vary μ h (point) = refl
  vary μ h (pi _ _) = refl
  vary μ h (lam _ _) = refl
  vary μ h (app _ _) = refl
  vary μ h (sigma _ _) = refl
  vary μ h (pair _ _ _) = refl
  vary μ h (fst _) = refl
  vary μ h (snd _) = refl

  vary-list : ∀ μ {ρ τ} → Agree ρ τ → ∀ ts → Same (vals μ ρ ts) (vals μ τ ts)
  vary-list μ h [] = none
  vary-list μ h (t ∷ ts) = more (vary μ h t) (vary-list μ h ts)

load-agree : ∀ {ρ τ as bs} → Agree ρ τ → Same as bs → Agree (load ρ as) (load τ bs)
load-agree h none = h
load-agree h (more e t) = load-agree (extend-agree e h) t

pull : World → Images → World
pull μ σ i = op (λ as → val μ (load base as) (σ i))
  (λ h → vary μ (load-agree {base} {base} (λ _ → refl) h) (σ i))
