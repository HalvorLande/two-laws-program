{-# OPTIONS --safe --without-K #-}

module Wall1.ProjectKlop where

-- Closed RAW terms. No typing of self-application is asserted.
-- Adapted from H. Barendregt and J. W. Klop, Applications of Infinitary
-- Lambda Calculus, §5, Def. 5.1 (Staples) and Prop. 5.2, preprint p. 24.
-- https://cs.ru.nl/~henk/2009BarKlop.pdf#page=24
-- The repeated index implements the nonlinear test using the proposed
-- rule itself. We need no fixpoint constant, no primitive equality test,
-- and no infinitary reduction. Both branches of the peak are finite.
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import LawV2.GenericSubstitutionNaturality
open import Wall1.ConsumerSyntax using (Empty)
open import Wall1.CompositionSyntax using (up; here)
open import Wall1.FunIndexBackend using (C)
open import Wall1.ProjectStep using (R; Step; Steps; done; more; append;
  ap₁; ap₂; lam₁; lam₂; pi₁; pi₂; beta; compute; read) renaming (inside to lift)

private variable
  V W : Set
  a b c t u : KTm V

-- The inert result e must be syntactically different from the point.
-- Choose the Unit type so that there is no dependence on free variables.
e : KTm V
e = k-unit-ty

D : KTm V → KTm V → KTm V
D p q = R p (C k-unit-ty q e k-unit)

L F : KTm V → KTm V
L x = k-lam k-unit-ty (D (up x) (k-app here here))
F x = k-app (L x) (L x)

T X : KTm V
T = k-lam k-unit-ty (F (k-app here here))
X = k-app T T

-- X → F(X) → D(X,F(X)) → D(F(X),F(X)) → e
first : Steps (F (X {V})) e
first = more beta (more (ap₁ (ap₂ beta)) (more read done))

start : Steps (X {V}) e
start = more beta first

private
  on-input : Steps (L (X {V})) (L e)
  on-input {V} = lift {f = λ x → k-lam k-unit-ty (D x (k-app here here))}
    (λ p → lam₂ (ap₁ (ap₂ p))) (start {Lift V})

-- The competing branch reduces both copies of X underneath the
-- two outer lambdas of F(X), with no reduction at the root.
second : Steps (F (X {V})) (F e)
second = append (lift ap₁ on-input) (lift ap₂ on-input)

-- Every step on the right-hand branch only unfolds a new layer.
-- Precisely one position remains active after each finite reduction.
tower : Nat → KTm V
tower zero = F e
tower (suc n) = D e (tower n)

private
  absurd : ∀ {A : Set} → Empty → A
  absurd ()

  not-point : ∀ n → tower {V} n ≡ k-unit → Empty
  not-point zero ()
  not-point (suc n) ()

  not-result : ∀ n → tower {V} n ≡ e → Empty
  not-result zero ()
  not-result (suc n) ()

  -- No outer read since t is different from e. No inner Unit
  -- contraction since t is different from the point.
  inside : (t ≡ e → Empty) → (t ≡ k-unit → Empty) →
           Step (D e t) u → Σ _ λ v → Σ (Step t v) λ _ → u ≡ D e v
  inside h _ read = absurd (h refl)
  inside _ _ (ap₁ (ap₁ ()))
  inside _ _ (ap₁ (ap₂ ()))
  inside _ _ (ap₂ (ap₁ (ap₁ (ap₁ ()))))
  inside _ _ (ap₂ (ap₁ (ap₁ (ap₂ (lam₁ ())))))
  inside _ _ (ap₂ (ap₁ (ap₁ (ap₂ (lam₂ ())))))
  inside _ _ (ap₂ (ap₁ (ap₂ ())))
  inside _ _ (ap₂ (ap₂ (ap₂ ())))
  inside _ h (ap₂ (ap₂ (ap₁ compute))) = absurd (h refl)
  inside _ _ (ap₂ (ap₂ (ap₁ (ap₂ s)))) = _ , s , refl
  inside _ _ (ap₂ (ap₂ (ap₁ (ap₁ (ap₂ (lam₁ ()))))))
  inside _ _ (ap₂ (ap₂ (ap₁ (ap₁ (ap₂ (lam₂ ()))))))
  inside _ _ (ap₂ (ap₂ (ap₁ (ap₁ (ap₁ (ap₁ ()))))))
  inside _ _ (ap₂ (ap₂ (ap₁ (ap₁ (ap₁ (ap₂ (lam₁ ())))))))
  inside _ _ (ap₂ (ap₂ (ap₁ (ap₁ (ap₁ (ap₂ (lam₂ (pi₁ ()))))))))
  inside _ _ (ap₂ (ap₂ (ap₁ (ap₁ (ap₁ (ap₂ (lam₂ (pi₂ ()))))))))

  frozen : Step (L e) u → Empty
  frozen (lam₁ ())
  frozen (lam₂ h) with inside (λ ()) (λ ()) h
  ... | _ , ap₁ () , _
  ... | _ , ap₂ () , _

unfold : ∀ n → Step (tower n) u → u ≡ tower (suc n)
unfold zero beta = refl
unfold zero (ap₁ s) = absurd (frozen s)
unfold zero (ap₂ s) = absurd (frozen s)
unfold (suc n) s with inside (not-result n) (not-point n) s
... | _ , p , refl rewrite unfold n p = refl

advance : ∀ n → Step (tower {V} n) (tower (suc n))
advance zero = beta
advance (suc n) = ap₂ (ap₂ (ap₁ (ap₂ (advance n))))

only : ∀ n → Steps (tower n) u → Σ Nat (λ m → u ≡ tower m)
only n done = n , refl
only n (more p ps) with unfold n p
... | refl = only (suc n) ps

apart : Steps e t → Steps (F e) t → Empty
apart (more () _) _
apart done h with only zero h
... | m , eq = not-result m (sym eq)

-- A confluence claim even for terms with no free variables is false.
Closed = KTm Empty
Confluent : Set
Confluent = ∀ {p q r : Closed} → Steps p q → Steps p r →
            Σ _ λ z → Σ (Steps q z) λ _ → Steps r z

counterexample : Confluent → Empty
counterexample conf with conf first second
... | _ , p , q = apart p q
