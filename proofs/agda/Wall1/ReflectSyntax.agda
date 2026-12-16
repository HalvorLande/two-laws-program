{-# OPTIONS --safe --without-K #-}

-- The successful grammar of the first four public grants. The compiler
-- is total, but no theorem reads an unsupported constructor back as a
-- public expression. Slots are absolute names, locals count from zero.
module Wall1.ReflectSyntax where

open import Wall1.ReturnSyntax public hiding (Tel; _≈_; lift)
  renaming (rename to ren; under to raise-images; apply to fill)
open import Wall1.TransportAnchor using (pi; sigma; pair; lam; app; fst; snd)
open import LawV2.GenericSubstitutionNaturality public using
  (KTm; Lift; bound; free; k-var; k-sort; k-global; k-unit; k-unit-ty;
   k-app; k-lam; k-pi; rename; subst; lift-ren; lift-sub; Sub;
   cong; cong₂; cong₃; trans; sym; _∘_)
open import Agda.Builtin.Equality using (_≡_; refl) public
open import Agda.Builtin.Sigma using (Σ; _,_) public
import Wall1.ConsumerSyntax as K
import Wall1.CompositionSyntax as C
import Wall1.SpecializeDiamond as S

private variable V W : Set

mutual
  data Face : Expr → Set where
    universe : ∀ {i} → Face (sort i)
    variable′ : ∀ {i} → Face (local i)
    named : ∀ {i as} → Faces as → Face (meta i as)
    owner : Face unit-type
    star : Face point
    action : ∀ {A b t} → Face A → Face b → Face t → Face (elim A b t)

  data Faces : List Expr → Set where
    []ᶠ : Faces []
    _∷ᶠ_ : ∀ {a as} → Face a → Faces as → Faces (a ∷ as)
infixr 5 _∷ᶠ_

record Env (V : Set) : Set where
  constructor env
  field
    head arg : Nat → KTm V
open Env public

bind : Env V → Env (Lift V)
bind γ = env (C.up ∘ head γ) (push C.here (C.up ∘ arg γ))

enter : Env V → KTm V → Env V
enter γ a = env (head γ) (push a (arg γ))

clear : Env V → Env V
clear γ = env (head γ) (λ _ → k-unit)

mutual
  emit : Env V → Expr → KTm V
  emit γ (sort i) = k-sort i
  emit γ (local i) = arg γ i
  emit γ (meta i as) = feed γ (head γ i) as
  emit γ unit-type = k-unit-ty
  emit γ point = k-unit
  emit γ (elim A b t) =
    K.use (k-lam k-unit-ty (emit (bind γ) A)) (emit γ b) (emit γ t)
  emit γ _ = k-unit

  feed : Env V → KTm V → List Expr → KTm V
  feed γ f [] = f
  feed γ f (a ∷ as) = feed γ (k-app f (emit γ a)) as

-- Compile a slot type. The caller initially clears the local stack.
row : Env V → List Expr → Expr → KTm V
row γ [] B = emit γ B
row γ (A ∷ As) B = k-pi (emit γ A) (row (bind γ) As B)

data Name : Set where
  slot pos : Nat → Name

record Frame (V : Set) : Set where
  constructor frame
  field
    global position : Nat → V
    read : V → Name
    back-g : ∀ i → read (global i) ≡ slot i
    back-l : ∀ i → read (position i) ≡ pos i
open Frame public

initial : Frame Name
initial = frame slot pos (λ i → i) (λ _ → refl) (λ _ → refl)

next : Name → Name
next (slot i) = slot i
next (pos i) = pos (suc i)

under-name : (V → Name) → Lift V → Name
under-name r bound = pos 0
under-name r (free a) = next (r a)

fresh : Frame V → Frame (Lift V)
fresh F = frame (free ∘ global F) (push bound (free ∘ position F)) (under-name (read F))
  (λ i → cong next (back-g F i)) (λ { zero → refl ; (suc i) → cong next (back-l F i) })

view : Frame V → Env V
view F = env (k-var ∘ global F) (k-var ∘ position F)

code : Frame V → Expr → KTm V
code F = emit (view F)

-- The motive binder inserts a variable, not a term. Push and map
-- commute pointwise (not definitionally for an unknown local index).
