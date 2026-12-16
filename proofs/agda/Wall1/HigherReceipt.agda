{-# OPTIONS --safe --without-K #-}

-- Ordinary higher-order intermediates versus a higher-order argument
-- at the delivery boundary. A simply typed sublanguage with products,
-- functions, and ONLY the R constructor of constant target Unit.
module Wall1.HigherReceipt where

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (_,_)
open import LawV2.SelfContainmentGenerativity using
  (Fin; fzero; fsuc; _×_; _,_; ⊤; tt; ¬_; cong; trans; sym)
open _×_ using (proj₁; proj₂)
open import Wall1.OpenNormalization
import Wall1.FixedNeutral as F
import Wall1.FixedExpression as E
import Wall1.OpenService as O

infixr 5 _⇒_
infixr 6 _⊗_
data Ty : Set where
  U : Ty
  _⇒_ _⊗_ : Ty → Ty → Ty

Op = U ⇒ U ⇒ U
Code = Op ⇒ U

data Var : List Ty → Ty → Set where
  top : ∀ {Γ A} → Var (A ∷ Γ) A
  pop : ∀ {Γ A B} → Var Γ A → Var (B ∷ Γ) A

-- n global binary operations and a single open mark. Locally bound
-- variables can have arbitrary simple types, with no order bound.
data Exp (n : Nat) (Γ : List Ty) : Ty → Set where
  var : ∀ {A} → Var Γ A → Exp n Γ A
  point₀ mark : Exp n Γ U
  elim : Exp n Γ U → Exp n Γ U → Exp n Γ U
  op : Fin n → Exp n Γ Op
  lam : ∀ {A B} → Exp n (A ∷ Γ) B → Exp n Γ (A ⇒ B)
  app : ∀ {A B} → Exp n Γ (A ⇒ B) → Exp n Γ A → Exp n Γ B
  pair : ∀ {A B} → Exp n Γ A → Exp n Γ B → Exp n Γ (A ⊗ B)
  fst : ∀ {A B} → Exp n Γ (A ⊗ B) → Exp n Γ A
  snd : ∀ {A B} → Exp n Γ (A ⊗ B) → Exp n Γ B

Val : Nat → Ty → Set
Val m U = Term m
Val m (A ⇒ B) = Val m A → Val m B
Val m (A ⊗ B) = Val m A × Val m B

Env : Nat → List Ty → Set
Env m [] = ⊤
Env m (A ∷ Γ) = Val m A × Env m Γ

private
  variable
    n m : Nat
    Γ : List Ty
    A : Ty

  lookup : ∀ {m Γ A} → Var Γ A → Env m Γ → Val m A
  lookup top (v , _) = v
  lookup (pop i) (_ , vs) = lookup i vs

eval : Sub n m → Exp n Γ A → Env m Γ → Val m A
eval σ (var i) vs = lookup i vs
eval σ point₀ vs = star
eval σ mark vs = image σ
eval σ (elim p q) vs = R (eval σ p vs) (eval σ q vs)
eval σ (op i) vs = apply (body σ i)
eval σ (lam e) vs = λ x → eval σ e (x , vs)
eval σ (app f p) vs = eval σ f vs (eval σ p vs)
eval σ (pair p q) vs = eval σ p vs , eval σ q vs
eval σ (fst p) vs = proj₁ (eval σ p vs)
eval σ (snd p) vs = proj₂ (eval σ p vs)

-- The fundamental lemma uses a relation at functions, no equality
-- between functions and no normalization axiom for the mixed checker.
Rel : Sub n m → (A : Ty) → Val n A → Val m A → Set
Rel σ U p q = sub σ p ≡ q
Rel σ (A ⇒ B) f g = ∀ x y → Rel σ A x y → Rel σ B (f x) (g y)
Rel σ (A ⊗ B) p q = Rel σ A (proj₁ p) (proj₁ q) × Rel σ B (proj₂ p) (proj₂ q)

Related : Sub n m → (Γ : List Ty) → Env n Γ → Env m Γ → Set
Related σ [] _ _ = ⊤
Related σ (A ∷ Γ) (p , xs) (q , ys) = Rel σ A p q × Related σ Γ xs ys

private
  variable-law : ∀ (σ : Sub n m) (i : Var Γ A) xs ys → Related σ Γ xs ys →
                 Rel σ A (lookup i xs) (lookup i ys)
  variable-law σ top (x , xs) (y , ys) (h , _) = h
  variable-law σ (pop i) (x , xs) (y , ys) (_ , h) = variable-law σ i xs ys h

fundamental : ∀ (σ : Sub n m) (e : Exp n Γ A) xs ys → Related σ Γ xs ys →
              Rel σ A (eval identity e xs) (eval σ e ys)
fundamental σ (var i) xs ys h = variable-law σ i xs ys h
fundamental σ point₀ xs ys h = refl
fundamental σ mark xs ys h = refl
fundamental σ (elim a b) xs ys h
  rewrite fundamental σ a xs ys h | fundamental σ b xs ys h = refl
fundamental σ (op i) xs ys h p .(sub σ p) refl q .(sub σ q) refl = refl
fundamental σ (lam e) xs ys h x y k = fundamental σ e (x , xs) (y , ys) (k , h)
fundamental σ (app f p) xs ys h =
  fundamental σ f xs ys h (eval identity p xs) (eval σ p ys) (fundamental σ p xs ys h)
fundamental σ (pair p q) xs ys h = fundamental σ p xs ys h , fundamental σ q xs ys h
fundamental σ (fst p) xs ys h = proj₁ (fundamental σ p xs ys h)
fundamental σ (snd p) xs ys h = proj₂ (fundamental σ p xs ys h)

-- Any such fixed receiver, with only the first-order global premises
-- left open, has one representative in the original term grammar.
represent : Exp n [] U → Term n
represent e = eval identity e tt

natural : ∀ (e : Exp n [] U) (σ : Sub n m) → sub σ (represent e) ≡ eval σ e tt
natural e σ = fundamental σ e tt tt tt

module FirstOrder (e : Exp (suc n) [] U) where
  Accepted : ∀ {m} → Sub (suc n) m → Term m → Set
  Accepted σ p = p ≈ eval σ e tt

  module Limit (send : Term 1 → E.Data n) where
    module A = O.Any Accepted send

    instances : A.Instances
    instances t eq p = step′ O.plain , step′ O.tagged
      where
      step′ : ∀ b → Accepted (O.test (send p) b) (sub (O.test (send p) b) t)
      step′ b = join (along (O.test (send p) b) eq) (identical (natural e (O.test (send p) b)))

    impossible : ¬ A.Correct
    impossible correct = A.impossible instances correct (represent e , same)

    no-receiver :
      (∀ p → eval (O.test (send p) O.plain) e tt ≈ sub F.plain p) →
      ¬ (∀ p → eval (O.test (send p) O.tagged) e tt ≈ sub F.tagged p)
    no-receiver h k = impossible
      (λ p → (λ r eq → join eq (h p)) , (λ r eq → join eq (k p)))

-- For each p the sender can instead abstract over the operation itself.
-- The stored term has no global selectors and is formed before choosing
-- any body. Only the common z is in scope. At reception one fixed
-- application works. The receiver does not inspect syntax or an index.
abstract-body : Term 1 → Exp zero (Op ∷ []) U
abstract-body star = point₀
abstract-body z = mark
abstract-body (R p q) = elim (abstract-body p) (abstract-body q)
abstract-body (ask fzero p q) = app (app (var top) (abstract-body p)) (abstract-body q)

send : Term 1 → Exp zero [] Code
send p = lam (abstract-body p)

receive : Exp 1 (Code ∷ []) U
receive = app (var top) (op fzero)

-- The original open mark also moves under the caller's substitution.
drop : Sub 1 m → Sub zero m
drop σ = images (image σ) (λ ())

deliver : Sub 1 m → Term 1 → Term m
deliver σ p = eval σ receive (eval (drop σ) (send p) tt , tt)

exact : ∀ (σ : Sub 1 m) p → deliver σ p ≡ sub σ p
exact σ star = refl
exact σ z = refl
exact σ (R p q) rewrite exact σ p | exact σ q = refl
exact σ (ask fzero p q) rewrite exact σ p | exact σ q = refl

composite : ∀ (σ : Sub 1 m) (τ : Sub m n) p →
            sub τ (deliver σ p) ≡ deliver (compose σ τ) p
composite σ τ p rewrite exact σ p | exact (compose σ τ) p = composes σ τ p
