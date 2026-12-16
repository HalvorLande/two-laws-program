{-# OPTIONS --safe --without-K #-}

module Wall1.CoverInverse where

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
open import Wall1.CoverDevelopment using (count; reduces; reaches; many)
open import Wall1.CoverSimulation using (iterate)
open import Wall1.CoverForward using (Presented)
open import Wall1.ForkLift using (to-normal)
private variable
  Z V : Set
  M : Z → Set
  α : Z → Nat
  i : Z → V
  δ : V → Nat
  n : Nat
  a b : KTm V

-- Enlarge public syntax at exactly one position. The motive may also
-- be a partially applied, marked binary name.
data Form {Z : Set} (M : Z → Set) {V : Set} (i : Z → V) (δ : V → Nat) :
          Nat → KTm V → Set where
  universe : ∀ {n} → Form M i δ 0 (k-sort n)
  owner : Form M i δ 0 k-unit-ty
  point : Form M i δ 0 k-unit
  name : ∀ x → Form M i δ (δ x) (k-var x)
  feed : ∀ {n f a} → Form M i δ (suc n) f → Form M i δ 0 a → Form M i δ n (k-app f a)
  motive : ∀ {t} → Form M (higher i) (extend δ) 0 t →
           Form M i δ 2 (k-app (k-global 0) (k-lam k-unit-ty t))
  partial : ∀ {x a} → M x → Form M i δ 0 a →
            Form M i δ 2 (k-app (k-global 0) (k-app (k-var (i x)) a))

origin : ∀ {g} → Rel α M i a b → b ≡ k-global g → a ≡ k-global g
origin (global _) refl = refl
origin (full _ _ p _ _) e with root p
... | applied with e
... | ()

domain : Rel α M i a b → b ≡ k-unit-ty → a ≡ k-unit-ty
domain unit refl = refl
domain (full _ _ p _ _) e with root p
... | applied with e
... | ()

private
  public-lam : ∀ {t : KTm V} {A B} → Public δ n t → t ≡ k-lam A B → K.Empty
  public-lam () refl

  absurd : ∀ {A : Set} → K.Empty → A
  absurd ()

mutual
  read : (∀ x → α x ≡ δ (i x)) → Rel α M i a b → Public δ n b → Form M i δ n a
  read h (var x) (P.name _) = name x
  read h (level _) P.level = universe
  read h star P.star = point
  read h unit P.unit = owner
  read h (app f a) (P.feed p q) = feed (read h f p) (read h a q)
  read h (app f a) (P.motive p) with origin f refl
  ... | refl = inspect h a refl p
  read h (full {x = x} m e t p q) r with extract h t r
  ... | refl , u , v = feed (feed (binary (trans (sym (h x)) e)) (read h p u)) (read h q v)
    where
    binary : ∀ {V Z} {M : Z → Set} {i : Z → V} {δ x} →
             δ x ≡ 2 → Form M i δ 2 (k-var x)
    binary {x = x} e rewrite sym e = name x

  inspect : ∀ {t} → (∀ x → α x ≡ δ (i x)) → Rel α M i a b →
            b ≡ k-lam k-unit-ty t → Public (extend δ) 0 t →
            Form M i δ 2 (k-app (k-global 0) a)
  inspect h (lam p q) refl u with domain p refl
  ... | refl = motive (read h q u)
  inspect h (head _ _ _) refl ()
  inspect {δ = δ} {i = i} h (half m e p q) refl u
    with extract {δ = extend δ} {i = higher i} h p u
  ... | _ , s , _ = partial m (read h q (down s))
  inspect h (full _ _ p _ _) e u with root p
  ... | applied with e
  ... | ()

-- Pull the observation back in lockstep. Even when the original
-- computation was not known to normalize, this produces a reduct.
pull : ∀ {α : V → Nat} {M : V → Set} {a b} →
       Rel α M id a b → Presented α b →
       Σ _ (λ t → (a S.↠ t) × Form M id α 0 t)
pull {α = α} {a = a} p (u , q , e) with count (to-normal (P.normal q) e)
... | k , r = many k a , reduces k a ,
  read (λ _ → refl) (iterate {δ = α} (λ _ → refl) k p) (transfer (reaches (P.normal q) r) q)
  where
  transfer : ∀ {t u} → t ≡ u → Public α 0 u → Public α 0 t
  transfer refl p = p
