{-# OPTIONS --safe --without-K #-}

module Wall1.ProjectTypedReducible where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.GenericSubstitutionNaturality
import Wall1.ConsumerSyntax as K
import Wall1.ProjectStep as P
open K using (use)
open P using (R)
open import Wall1.ProjectTypedStrong

-- Simple shapes record how many arguments a value may receive.
-- Ground suffices both for data and for type expressions.
infixr 25 _⇒_
infixr 30 _⊗_
data Shape : Set where
  ground : Shape
  _⇒_ _⊗_ : Shape → Shape → Shape

private variable
  V : Set
  a b f g p x t u : KTm V

Val : Shape → KTm V → Set
Val ground t = Strong t
Val (A ⇒ B) t = Σ (Strong t) λ _ → ∀ {x} → Val A x → Val B (k-app t x)
Val (A ⊗ B) t = Σ (Strong t) λ _ → Σ (Val A (k-fst t)) λ _ → Val B (k-snd t)

terminates : (A : Shape) → Val A t → Strong t
terminates ground h = h
terminates (_ ⇒ _) h = fst h
terminates (_ ⊗ _) h = fst h

closed : (A : Shape) → Fast t u → Val A t → Val A u
closed ground p h = below h p
closed (A ⇒ B) p (s , f) = below s p , λ h → closed B (ap₁ p) (f h)
closed (A ⊗ B) p (s , x , y) = below s p , closed A (pr₁ p) x , closed B (pr₂ p) y

-- An application of a neutral cannot be a fresh head redex. The
-- partially applied global constants intentionally do not qualify.
data Neutral {V : Set} : KTm V → Set where
  variable′ : ∀ {x} → Neutral (k-var x)
  inert : Neutral (k-global 2)
  beta′ : ∀ {A b x} → Neutral (k-app (k-lam A b) x)
  use′ : ∀ {p m z} → Neutral (use p m z)
  reset′ : ∀ {z x} → Neutral (R z x)
  app′ : Neutral f → Neutral (k-app f a)
  fst′ : Neutral (k-fst p)
  snd′ : Neutral (k-snd p)

private
  impossible : {Z : Set} → Neutral (k-pair t a b) → Z
  impossible ()

  data Side {V : Set} (f a : KTm V) : KTm V → Set where
    fun : Fast f g → Side f a (k-app g a)
    arg : Fast a b → Side f a (k-app f b)

  split : Neutral f → Fast (k-app f a) t → Side f a t
  split () beta
  split (app′ (app′ ())) compute
  split (app′ ()) reset
  split _ (ap₁ p) = fun p
  split _ (ap₂ p) = arg p

neutral : (T : Shape) → Neutral t → (∀ {u} → Fast t u → Val T u) → Val T t
neutral ground _ h = acc h
neutral {t = t} (A ⇒ B) n h = acc (λ p → fst (h p)) , λ x → apply x (terminates A x)
  where
  apply : ∀ {a} → Val A a → Strong a → Val B (k-app t a)
  apply {a} x (acc s) = neutral B (app′ n) (λ p → branch (split n p))
    where
    branch : ∀ {u} → Side t a u → Val B u
    branch (fun p) = snd (h p) x
    branch (arg p) = apply (closed A p x) (s p)
neutral {t = t} (A ⊗ B) n h =
  acc (λ p → fst (h p)) , neutral A fst′ left , neutral B snd′ right
  where
  left : ∀ {u} → Fast (k-fst t) u → Val A u
  left fstβ = impossible n
  left (pr₁ p) = fst (snd (h p))

  right : ∀ {u} → Fast (k-snd t) u → Val B u
  right sndβ = impossible n
  right (pr₂ p) = snd (snd (h p))

var-val : (A : Shape) {i : V} → Val A (k-var i)
var-val A = neutral A variable′ (λ ())

dummy : (A : Shape) → Val A (k-global {V} 2)
dummy A = neutral A inert (λ ())
