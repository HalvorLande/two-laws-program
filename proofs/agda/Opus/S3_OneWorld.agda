{-# OPTIONS --safe --without-K #-}

-- Sprint 3, turn 13. A world that is cut off at a last shell L.
--
--   exact-below   each move goes up at most one shell, and below the last shell the moves of the
--                 finite world are those of the endless one. Then any chain of p moves agrees
--                 exactly for all that starts at least p shells below the last one
--   no-proof      if there is a world in which every clause has an error below d, then no
--                 argument from the clauses can show that some clause must have an error of d
module Opus.S3_OneWorld where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Opus.S2_AreaLaw using (sym; trans; cong)
open import Opus.S2_MustAnswer using (⊥; _≤_; +suc; +assoc; +comm)

length : {A : Set} → List A → Nat
length [] = 0
length (_ ∷ xs) = suc (length xs)

private
  step : ∀ {a b c} → a ≤ b → b ≤ c → a ≤ c
  step {a} (d , p) (e , q) = d + e , trans (sym (+assoc a d e)) (trans (cong (_+ e) p) q)

  more : ∀ {a b} c → a ≤ b → (a + c) ≤ (b + c)
  more {a} c (d , p) = d , trans (+assoc a c d) (trans (cong (a +_) (+comm c d)) (trans (sym (+assoc a d c)) (cong (_+ c) p)))

  first : ∀ a n → suc a ≤ (a + suc n)
  first a n = n , sym (+suc a n)

module _ {Move State : Set} (shell : State → Nat) (L : Nat)
  (endless finite : Move → State → State)
  (one-up : ∀ m x → shell (endless m x) ≤ suc (shell x))
  (same : ∀ m x → suc (shell x) ≤ L → finite m x ≡ endless m x) where

  chain : (Move → State → State) → List Move → State → State
  chain act [] x = x
  chain act (m ∷ ms) x = chain act ms (act m x)

  exact-below : ∀ ms x → (shell x + length ms) ≤ L → chain finite ms x ≡ chain endless ms x
  exact-below [] x low = refl
  exact-below (m ∷ ms) x low = trans
    (cong (chain finite ms) (same m x (step (first (shell x) (length ms)) low)))
    (exact-below ms (endless m x) (step (step (more (length ms) (one-up m x)) (0 , shift)) low))
    where
    zero-right : ∀ a → a + 0 ≡ a
    zero-right zero = refl
    zero-right (suc a) = cong suc (zero-right a)
    shift : suc (shell x) + length ms + 0 ≡ shell x + suc (length ms)
    shift = trans (zero-right _) (sym (+suc (shell x) (length ms)))

private
  never : ∀ {a} → suc a ≤ a → ⊥
  never {zero} (_ , ())
  never {suc a} (d , p) = never {a} (d , cong pred p)
    where open import Opus.S2_MustAnswer using (pred)

no-proof : {World Clause : Set} (error : World → Clause → Nat) (d : Nat) (w : World)
  → (∀ c → suc (error w c) ≤ d) → (∀ v → Σ Clause λ c → d ≤ error v c) → ⊥
no-proof error d w small must with must w
... | c , big = never (step (small c) big)
