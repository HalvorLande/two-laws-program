{-# OPTIONS --safe --cubical --guardedness #-}

module SelectionDepth.Closure where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; idEquiv; fiber; equivCtr)
open import Cubical.Foundations.HLevels using (isProp→; isPropΠ)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Sigma using (_×_; Σ-cong-equiv; Σ-cong-equiv-snd)
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Empty using (⊥; isProp⊥)

private
  variable
    ℓ : Level
    A B : Type ℓ

-- A is the more detailed cone. r forgets some checks or witnesses.
-- A standing, admissible fallback is unbeaten precisely when no
-- available rival passes the test T. The test only sees public data.
Fallback : (A → B) → (B → Type ℓ) → Type _
Fallback {A = A} r T = (a : A) → T (r a) → ⊥

module Tests {ℓ : Level} {A B : Type ℓ} (r : A → B) where
  -- This implication is automatic even when r drops entire options.
  restrict : (T : B → Type ℓ) → Fallback (λ b → b) T → Fallback r T
  restrict T no a = no (r a)

  Reflects : Type (ℓ-suc ℓ)
  Reflects = (T : B → Type ℓ) → Fallback r T → Fallback (λ b → b) T

  Dense : Type ℓ
  Dense = (b : B) → (fiber r b → ⊥) → ⊥

  -- Exact constructive characterization. Neither direction chooses a lift.
  detect : Reflects → Dense
  detect reflect b absent =
    reflect (λ y → y ≡ b) (λ a p → absent (a , p)) b refl

  reflect : Dense → Reflects
  reflect dense T no b t =
    dense b (λ { (a , p) → no a (subst T (sym p) t) })

-- Ready combines sufficiency and primeness. Better is strict preference.
-- The result works for every relation, hence for strict parts of preorders.
record Rule {ℓ : Level} (B : Type ℓ) : Type (ℓ-suc ℓ) where
  field
    Ready : B → Type ℓ
    Better : B → B → Type ℓ

  Rival : B → B → Type ℓ
  Rival x y = Ready y × Better y x

  Eligible : {A : Type ℓ} → (A → B) → B → Type ℓ
  Eligible r x = Ready x × Fallback r (Rival x)

  Steps : {A : Type ℓ} → (A → B) → Type ℓ
  Steps {A} r = Σ[ a ∈ A ] Eligible r (r a)

  -- Every eligible coarse label stays eligible on each surviving lift.
  -- The converse must account for the competitors as well.
  promote : {A : Type ℓ} (r : A → B) (x : B) →
            Eligible (λ b → b) x → Eligible r x
  promote r x (ready , no) = ready , Tests.restrict r (Rival x) no

  descend : {A : Type ℓ} (r : A → B) → Tests.Dense r →
            (x : B) → Eligible r x → Eligible (λ b → b) x
  descend r dense x (ready , no) = ready , Tests.reflect r dense (Rival x) no

  -- Contractible fibers recover proof-relevant steps, including ties.
  steps : {A : Type ℓ} (e : A ≃ B) → Steps (fst e) ≃ Steps (λ b → b)
  steps e = Σ-cong-equiv e λ a →
    Σ-cong-equiv (idEquiv (Ready (fst e a))) λ _ → same (Rival (fst e a))
    where
    r = fst e
    dense : Tests.Dense r
    dense b no = no (equivCtr e b)
    same : (T : B → Type ℓ) → Fallback r T ≃ Fallback (λ b → b) T
    same T = isoToEquiv (iso (Tests.reflect r dense T) (Tests.restrict r T)
                             (λ _ → isPropΠ (λ _ → isProp→ isProp⊥) _ _)
                             (λ _ → isPropΠ (λ _ → isProp→ isProp⊥) _ _))

-- Both presentations use the same history type and public update.
-- Seal may depend on the entire history. No finite-memory premise.
record Process {ℓ : Level} (H : Type ℓ) : Type (ℓ-suc ℓ) where
  field
    Public : H → Type ℓ
    rule : (h : H) → Rule (Public h)
    seal : (h : H) → Public h → H

  module View (Cone : H → Type ℓ) (r : (h : H) → Cone h → Public h) where
    Runs : ℕ → H → H → Type ℓ
    Runs zero h t = h ≡ t
    Runs (suc n) h t = Σ[ w ∈ Rule.Steps (rule h) (r h) ]
                         Runs n (seal h (r h (fst w))) t

  module Base = View Public (λ _ b → b)

  module Compare (Cone : H → Type ℓ) (e : (h : H) → Cone h ≃ Public h) where
    module Full = View Cone (λ h → fst (e h))

    histories : (n : ℕ) (h t : H) → Full.Runs n h t ≃ Base.Runs n h t
    histories zero h t = idEquiv (h ≡ t)
    histories (suc n) h t =
      Σ-cong-equiv (Rule.steps (rule h) (e h)) λ w →
        histories n (seal h (fst (e h) (fst w))) t

-- Interface to a sealed-extension calculus. Schema ranges over a fixed
-- family of proposals at each history, even those with no realizations.
-- The parameter k counts arities above two, independently of run length.
module Sealing {ℓ : Level} {H : Type ℓ}
  (Schema : H → Type ℓ)
  (Real : ℕ → (h : H) → Schema h → Type ℓ) where

  Options : ℕ → H → Type ℓ
  Options j h = Σ (Schema h) (Real j h)

  module Local (rank : (h : H) → Rule (Options 2 h))
               (adjoin : (h : H) → Options 2 h → H) where
    foundation : Process H
    Process.Public foundation = Options 2
    Process.rule foundation = rank
    Process.seal foundation = adjoin

    module Depth (k : ℕ)
      (stabilize : (h : H) (x : Schema h) → Real (suc (suc k)) h x ≃ Real 2 h x) where
      restriction : (h : H) → Options (suc (suc k)) h ≃ Options 2 h
      restriction h = Σ-cong-equiv-snd (stabilize h)

      module Comparison = Process.Compare foundation (Options (suc (suc k))) restriction
      open Comparison public using (histories)
