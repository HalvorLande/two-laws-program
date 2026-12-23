{-# OPTIONS --safe --without-K #-}

-- Sprint 4, turn 17. What a second hostile reading put right.
--
--   nothing-beside     a half turn changes the two sides of a cut. The flow and the boost change sign, and what
--                      no move changes (a charge) does not. Then nothing of that kind stands beside the boost
--   flow-is-boost          so the flow is the boost
--   no-stretch         finitely large amounts cannot be made of ever larger ones: if to every value in a room
--                      there is another twice as large, all values are zero. So a finite room has no exact boosts
module Opus.S4_HalfTurn where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Opus.S2_AreaLaw using (sym; trans; cong; cong₂)
open import Opus.S2_MustAnswer using (⊥; +suc; +comm; +assoc; cancelˡ)

-- Amounts that may be negative, with nothing but what the proof needs.
module Sides {M : Set} (_⊕_ : M → M → M) (O : M)
  (assoc : ∀ a b c → (a ⊕ b) ⊕ c ≡ a ⊕ (b ⊕ c)) (comm : ∀ a b → a ⊕ b ≡ b ⊕ a) (nil : ∀ a → O ⊕ a ≡ a)
  (halves : ∀ a → a ⊕ a ≡ O → a ≡ O) where

  private
    cross : ∀ a b c d → (a ⊕ b) ⊕ (c ⊕ d) ≡ (a ⊕ c) ⊕ (b ⊕ d)
    cross a b c d =
      trans (assoc a b (c ⊕ d))
      (trans (cong (a ⊕_) (trans (sym (assoc b c d)) (trans (cong (_⊕ d) (comm b c)) (assoc c b d))))
      (sym (assoc a c (b ⊕ d))))

  nothing-beside : (flow boost rest : M) (turn : M → M) →
    (∀ a b → turn (a ⊕ b) ≡ turn a ⊕ turn b) →
    flow ≡ boost ⊕ rest →
    flow ⊕ turn flow ≡ O → boost ⊕ turn boost ≡ O → turn rest ≡ rest → rest ≡ O
  nothing-beside flow boost rest turn adds split sides sides′ still =
    halves rest
      (trans (sym (nil (rest ⊕ rest)))
      (trans (cong (_⊕ (rest ⊕ rest)) (sym sides′))
      (trans (sym (cross boost rest (turn boost) rest))
      (trans (cong ((boost ⊕ rest) ⊕_) (trans (cong (turn boost ⊕_) (sym still)) (sym (adds boost rest))))
      (trans (cong₂ _⊕_ (sym split) (cong turn (sym split))) sides)))))

  flow-is-boost : (flow boost rest : M) (turn : M → M) →
    (∀ a b → turn (a ⊕ b) ≡ turn a ⊕ turn b) →
    flow ≡ boost ⊕ rest →
    flow ⊕ turn flow ≡ O → boost ⊕ turn boost ≡ O → turn rest ≡ rest → flow ≡ boost
  flow-is-boost flow boost rest turn adds split sides sides′ still =
    trans split (trans (cong (boost ⊕_) (nothing-beside flow boost rest turn adds split sides sides′ still))
      (trans (comm boost O) (nil boost)))

-- A room with values v, none above `top` (the difference is `gap`).
module Room {I : Set} (v gap : I → Nat) (top : Nat) (fits : ∀ i → v i + gap i ≡ top)
  (twice : ∀ i → Σ I (λ j → v j ≡ v i + v i)) where

  private
    no : ∀ {n} → 0 ≡ suc n → ⊥
    no ()

    absurd : {A : Set} → ⊥ → A
    absurd ()

    too-much : ∀ t e g → suc (t + e) + g ≡ t → ⊥
    too-much t e g p = no (sym (cancelˡ t _ 0 (trans (+suc t (e + g)) (trans (cong suc (sym (+assoc t e g))) (trans p (+comm 0 t))))))

  -- From a value above zero one gets as high as one likes.
  climb : ∀ n i k → v i ≡ suc k → Σ I (λ j → Σ Nat (λ e → v j ≡ suc (n + e)))
  climb zero i k p = i , k , p
  climb (suc n) i k p with climb n i k p
  ... | j , e , q with twice j
  ... | l , r = l , (n + e) + e , trans r (trans (cong₂ _+_ q q) (cong suc (trans (+suc (n + e) (n + e)) (cong suc (rearrange n e)))))
    where
    rearrange : ∀ n e → (n + e) + (n + e) ≡ n + ((n + e) + e)
    rearrange n e = trans (+assoc n e (n + e)) (cong (n +_) (+comm e (n + e)))

  no-stretch : ∀ i → v i ≡ 0
  no-stretch i = go (v i) refl
    where
    go : ∀ x → v i ≡ x → v i ≡ 0
    go zero p = p
    go (suc k) p with climb top i k p
    ... | j , e , q = absurd (too-much top e (gap j) (trans (cong (_+ gap j) (sym q)) (fits j)))
