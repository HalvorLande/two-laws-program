{-# OPTIONS --safe --without-K #-}

module Wall1.Convergence where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import LawV2.SelfContainmentGenerativity using
  (⊥; ⊥-elim; ¬_; ⊤; tt; _×_; _,_; _⊎_; inl; inr)
open import Wall1.Marginal using (_⊑_; Productive; Gain; chain; Dec)

-- Study the clear, open part of a run with a common observation language.
-- States can carry strictly more information than their observations.
-- Composition with the actual selector needs just two local facts:
--   eligible steps are sufficient; a certified stop refutes sufficiency.
-- Thus the proof survives any further removal of dominated choices.
module Open {S Q Op : Set} (view : S → Q → Set) (add : S → Op → S)
            (Enough : S → Op → Set) where
  Halt : S → Set
  Halt h = ∀ x → ¬ Enough h x

  data Trace (h : S) : S → Set where
    start : Trace h h
    step : {k : S} → Trace h k → (x : Op) → Enough k x → Trace h (add k x)

  -- If an earlier sufficient move still contributes a missing answer,
  -- some move must remain sufficient. It may be a smaller residual.
  Residual : Set
  Residual = ∀ h k x → view h ⊑ view k → Enough h x →
             Productive (view k) (view (add h x)) → Σ Op (Enough k)

  Stable : Set
  Stable = ∀ h k x → view h ⊑ view k → view (add h x) ⊑ view (add k x)

  -- Unavailable/redundant offers can be represented as identity updates
  -- when this respects stability. No claim of stability for arbitrary code.
  permissive : Stable →
               (∀ k x → Productive (view k) (view (add k x)) → Enough k x) →
               Residual
  permissive m admit h k x hk _ (q , (a , no)) =
    x , admit k x (q , (m h k x hk q a , no))

  module Proof (settled : ∀ k q → Dec (view k q))
               (retained : ∀ h x → Enough h x → view h ⊑ view (add h x))
               (rest : Residual) where
    extends : {h k : S} → Trace h k → view h ⊑ view k
    extends start _ a = a
    extends (step {k} p x e) = chain (extends p) (retained k x e)

    least : {h j k : S} → Trace h j → view h ⊑ view k → Halt k → view j ⊑ view k
    least start hk _ = hk
    least {k = k} (step {s} p x e) hk stop q a with settled k q
    ... | inl b = b
    ... | inr no with rest s k x (least p hk stop) e (q , (a , no))
    ...   | y , g = ⊥-elim (stop y g)

    converge : {h j k : S} → Trace h j → Trace h k → Halt j → Halt k →
               (view j ⊑ view k) × (view k ⊑ view j)
    converge p r a b = least p (extends r) b , least r (extends p) a

-- A concrete obstruction for a stricter critical bar. Two atomic offers
-- have one common effect and one private effect each. They commute, and
-- every observation persists. Their marginal gains cease to cover cost 2
-- once the other has been taken. No name, chronological test or cost
-- change is involved. The two sufficient atoms are Pareto-incomparable.
module Overlap where
  data Q : Set where l shared r : Q
  data State : Set where empty left right both : State
  data Op : Set where L R : Op

  see : State → Q → Set
  see empty _ = ⊥
  see left r = ⊥
  see left _ = ⊤
  see right l = ⊥
  see right _ = ⊤
  see both _ = ⊤

  add : State → Op → State
  add empty L = left
  add empty R = right
  add left L = left
  add right R = right
  add _ _ = both

  commute : (s : State) → add (add s L) R ≡ add (add s R) L
  commute empty = refl
  commute left = refl
  commute right = refl
  commute both = refl

  Fresh : State → Op → Q → Set
  Fresh s x = Gain (see s) (see (add s x))

  Enough : State → Op → Set
  Enough s x = Σ Q λ a → Σ Q λ b → (¬ (a ≡ b)) × (Fresh s x a × Fresh s x b)
  open Open see add Enough

  take-L : Enough empty L
  take-L = l , shared , (λ ()) , ((tt , (λ z → z)) , (tt , (λ z → z)))

  take-R : Enough empty R
  take-R = r , shared , (λ ()) , ((tt , (λ z → z)) , (tt , (λ z → z)))

  singleton : {s : State} (q : Q) → (∀ a → ¬ see s a → a ≡ q) → Halt s
  singleton q only x (a , b , neq , ((_ , u) , (_ , v))) with only a u | only b v
  ... | refl | refl = neq refl

  end-L : Halt left
  end-L = singleton r λ { l n → ⊥-elim (n tt) ; shared n → ⊥-elim (n tt) ; r n → refl }

  end-R : Halt right
  end-R = singleton l λ { r n → ⊥-elim (n tt) ; shared n → ⊥-elim (n tt) ; l n → refl }

  fork : (Trace empty left × Halt left) × (Trace empty right × Halt right)
  fork = (step start L take-L , end-L) , (step start R take-R , end-R)

  incomparable : (¬ (see left ⊑ see right)) × (¬ (see right ⊑ see left))
  incomparable = (λ m → m l tt) , (λ m → m r tt)

  fails : ¬ Residual
  fails a with a empty left R (λ _ → ⊥-elim) take-R (r , (tt , (λ z → z)))
  ... | y , e = end-L y e
