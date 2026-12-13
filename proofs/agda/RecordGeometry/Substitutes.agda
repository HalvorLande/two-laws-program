{-# OPTIONS --safe --cubical --guardedness #-}

module RecordGeometry.Substitutes where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-suc; +-assoc; +-comm; min)
open import Cubical.Data.Nat.Order using (_<_; pred-≤-pred; ¬-<-zero)
import Cubical.Data.Empty as ⊥

-- Compare two admissible joins of equal gain between the same components.
-- Each substitute holds d - 1 extra names at degree d. Write σ(2) = s and
-- σ(3) = s + e. The balances below certify the increments without subtraction.
interiorExtra : ℕ → ℕ → ℕ
interiorExtra s e = (e + e) + s

endpoint-balance : (s : ℕ) → 0 + s ≡ s
endpoint-balance s = refl

interior-balance : (s e : ℕ) → s + interiorExtra s e ≡ (s + e) + (s + e)
interior-balance s e =
  cong (s +_) (sym (+-assoc e e s) ∙ cong (e +_) (+-comm e s))
  ∙ +-assoc s e (s + e)

-- The two direct bits and the other station's arbitrary surcharge c
-- are common to both offers. Only the chosen station changes.
endpoint : ℕ → ℕ → ℕ
endpoint s c = s + (2 + c)

interior : ℕ → ℕ → ℕ → ℕ
interior s e c = interiorExtra s e + (2 + c)

gap : (s e c : ℕ) → (e + e) + endpoint s c ≡ interior s e c
gap s e c = +-assoc (e + e) s (2 + c)

tie : (s c : ℕ) → endpoint s c ≡ interior s 0 c
tie s c = refl

cheaper : (s e c : ℕ) → endpoint s c < interior s (suc e) c
cheaper s e c = (e + suc e) , (+-suc (e + suc e) (endpoint s c) ∙ gap s (suc e) c)

-- A cap t on substitutes gives σ(d) = min(d,t).
excess : ℕ → ℕ
excess zero = 0
excess (suc zero) = 0
excess (suc (suc zero)) = 0
excess (suc (suc (suc t))) = 1

cap-balance : (t : ℕ) → min 2 t + excess t ≡ min 3 t
cap-balance zero = refl
cap-balance (suc zero) = refl
cap-balance (suc (suc zero)) = refl
cap-balance (suc (suc (suc t))) = refl

cap-tie : (t c : ℕ) → t < 3 → endpoint (min 2 t) c ≡ interior (min 2 t) (excess t) c
cap-tie zero c _ = refl
cap-tie (suc zero) c _ = refl
cap-tie (suc (suc zero)) c _ = refl
cap-tie (suc (suc (suc t))) c p =
  ⊥.rec (¬-<-zero (pred-≤-pred (pred-≤-pred (pred-≤-pred p))))

cap-cheaper : (t c : ℕ) → endpoint (min 2 (3 + t)) c <
                         interior (min 2 (3 + t)) (excess (3 + t)) c
cap-cheaper t c = cheaper 2 0 c
