{-# OPTIONS --safe --without-K #-}

-- Sprint 2, turn 25. "Nothing is preferred", said once.
--
--   joined-is-same   if a move turns x into y, then y has every property of x
--   same-is-joined   if y has every property of x, then a move turns x into y
--                    So "no property prefers one of them" and "one can be turned into
--                    the other" are one sentence, not two. A move need not be a change
--                    of the whole world: neighbourhoods will do.
--   step-by-step     if the next alternative can always be exchanged while the earlier
--                    ones stay, then any two choices with equally many alternatives
--                    can be turned into each other, alternative by alternative
--   fair             if all alternatives are joined and moves keep the odds, all odds
--                    are the same
--   too-strict       if moves also had to keep the number of hidden ways, that number
--                    would be the same for all, and no cut could answer to matter
module Opus.S2_OnePrinciple where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Agda.Builtin.Unit using (⊤; tt)
open import Opus.S2_AreaLaw using (sym; trans; cong; cong₂)
open import Opus.S2_MustAnswer using (⊥)
open import Opus.S2_FewerSentences using (Fin; first; next; sum)

-- ------------------------------------------------------- one sentence, two faces

module One {Situation : Set} (Move : Situation → Situation → Set)
  (stay : ∀ {x} → Move x x)
  (then : ∀ {x y z} → Move x y → Move y z → Move x z) where

  Kept : (Situation → Set) → Set
  Kept P = ∀ {x y} → Move x y → P x → P y

  joined-is-same : ∀ {x y} → Move x y → ∀ P → Kept P → P x → P y
  joined-is-same m P kept = kept m

  same-is-joined : ∀ {x y} → (∀ P → Kept P → P x → P y) → Move x y
  same-is-joined {x} all = all (Move x) (λ m n → then n m) stay

-- ------------------------------------------------------------- one at a time

module Steps {Move Thing : Set} (act : Move → Thing → Thing)
  (after : Move → Move → Move) (acts : ∀ g h x → act (after h g) x ≡ act h (act g x))
  (none : Move)
  (Beside : List Thing → Thing → Set) where    -- x can stand beside the things in l

  _on_ : Move → List Thing → List Thing
  g on [] = []
  g on (x ∷ l) = act g x ∷ (g on l)

  -- a choice: each alternative can stand beside the earlier ones
  Choice : List Thing → Set
  Choice [] = ⊤
  Choice (x ∷ l) = Σ (Beside l x) λ _ → Choice l

  SameNumber : List Thing → List Thing → Set
  SameNumber [] [] = ⊤
  SameNumber (_ ∷ l) (_ ∷ m) = SameNumber l m
  SameNumber _ _ = ⊥

  module _
    (keeps : ∀ g l x → Beside l x → Beside (g on l) (act g x))
    (next-one : ∀ l x y → Choice l → Beside l x → Beside l y → Σ Move λ g → Σ (g on l ≡ l) λ _ → act g x ≡ y) where

    private
      twice : ∀ g h l → after h g on l ≡ h on (g on l)
      twice g h [] = refl
      twice g h (x ∷ l) = cong₂ _∷_ (acts g h x) (twice g h l)

      carry : ∀ {l m x} → l ≡ m → Beside l x → Beside m x
      carry refl b = b

    step-by-step : ∀ l m → Choice l → Choice m → SameNumber l m → Σ Move λ g → g on l ≡ m
    step-by-step [] [] _ _ _ = none , refl
    step-by-step (x ∷ l) (y ∷ m) (bx , cl) (by , cm) n with step-by-step l m cl cm n
    ... | g , gl with next-one m (act g x) y cm (carry gl (keeps g l x bx)) by
    ... | h , (hm , hx) = after h g , cong₂ _∷_ (trans (acts g h x) hx) (trans (twice g h l) (trans (cong (h on_) gl) hm))

-- --------------------------------------------------------- what follows for odds

fair : {Move : Set} (n : Nat) (act : Move → Fin (suc n) → Fin (suc n)) (odds : Fin (suc n) → Nat) →
  (∀ g i → odds (act g i) ≡ odds i) →            -- moves keep the odds
  (∀ i → Σ Move λ g → act g first ≡ i) →          -- all alternatives are joined
  sum (suc n) odds ≡ suc n * odds first
fair n act odds kept joined = add (suc n) odds (λ i → trans (cong odds (sym (snd (joined i)))) (kept (fst (joined i)) first))
  where
  add : ∀ k (f : Fin k → Nat) {c} → (∀ i → f i ≡ c) → sum k f ≡ k * c
  add zero f e = refl
  add (suc k) f e = cong₂ _+_ (e first) (add k (λ i → f (next i)) (λ i → e (next i)))

too-strict : {Move Seen : Set} (act : Move → Seen → Seen) (ways : Seen → Nat) →
  (∀ g m → ways (act g m) ≡ ways m) →
  (∀ m n → Σ Move λ g → act g m ≡ n) →
  ∀ m n → ways m ≡ ways n
too-strict act ways kept joined m n = trans (sym (kept (fst (joined m n)) m)) (cong ways (snd (joined m n)))
