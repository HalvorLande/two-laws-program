{-# OPTIONS --safe --without-K #-}
module StreamA.AuditBets where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import LawV2.SelfContainmentGenerativity using
  (_≤_; z≤n; s≤s; ≤-trans; _×_; _,_; trans; cong; ¬_)
open import Wall1.FlatHistory
open import Wall1.FlatIndependence using (History; independence; Step; flash)
import Wall1.FlatTypes as T

Often : (Nat → Bool) → Set
Often p = ∀ n → Σ Nat λ m → (n ≤ m) × (p m ≡ true)

-- The two tests are fixed, not arbitrary functions with future access.
module Run (f : Nat → Bool) where
  check : Nat → Bool
  check n = audit (issue (path f n) (f n))

  predictable : ∀ n → check n ≡ head (cursor (path f n))
  predictable n = refl

  lamp : Nat → Bool
  lamp n = flash (issue (path f n) (f n))

  record Pass : Set where
    field
      fresh : Often f
      selected : Often check → ∀ n → Σ Nat λ m →
        (n ≤ m) × ((check m ≡ true) × (f m ≡ true))

  history : History f
  history = independence f

  right : ∀ n k → k ≤ n + k
  right zero zero = z≤n
  right zero (suc k) = s≤s (right zero k)
  right (suc n) k = ≤-trans (right n k) (up (n + k))
    where
    up : ∀ i → i ≤ suc i
    up zero = z≤n
    up (suc i) = s≤s (up i)

  left : ∀ n k → n ≤ n + k
  left zero k = z≤n
  left (suc n) k = s≤s (left n k)

  audits : Often f → Often check
  audits many n with many zero
  ... | i , _ , yes with History.revisited history (n + suc i) i (right n (suc i))
  ...   | m , late , _ , bound = m , ≤-trans (left n (suc i)) late ,
      trans (bound (issue (path f m) (f m)) refl) yes

  flashes : Pass → Often lamp
  flashes p n with Pass.selected p (audits (Pass.fresh p)) n
  ... | m , late , on , bit = m , late ,
    trans (cong (λ b → flash (seal (head (log (path f m))) b (f m))) on) bit

  still-flat : ∀ n → (¬ T.Products (height (path f (suc n)))) ×
                     (¬ T.Sums (height (path f (suc n))))
  still-flat n = Step.no-pi (History.continues history n) ,
                 Step.no-sigma (History.continues history n)
