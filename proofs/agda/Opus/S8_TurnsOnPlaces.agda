{-# OPTIONS --safe --without-K #-}

-- Turns that sit at places, and turns that nothing notices
-- (Sprint 8, turn 5).
--
--   1. A large turn that is made of small ones keeps whatever each small
--      one keeps. So if no step at a place changes odd into even, no
--      turn of the whole room does.
--   2. If a state is as odd after n halves have come up as it was
--      before, then n is even. That is the last step of row "even".
--   3. A turn that no thing notices can be left out: two turns that
--      differ by it do the same to every thing. Such turns stay idle
--      when one follows the other, and also in bunches of things.
--
-- That a wound turn lifts one level for each left-handed pair is not
-- shown here. It is counted by script.
module Opus.S8_TurnsOnPlaces where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import LawV2.SelfContainmentGenerativity using (cong; sym; trans)

module OnPlaces {State Place Mark : Set} (small : Place → State → State)
                (mark : State → Mark)
                (keeps : ∀ p s → mark (small p s) ≡ mark s) where

  whole : List Place → State → State
  whole []       s = s
  whole (p ∷ ps) s = small p (whole ps s)

  whole-keeps : ∀ ps s → mark (whole ps s) ≡ mark s
  whole-keeps []       s = refl
  whole-keeps (p ∷ ps) s = trans (keeps p (whole ps s)) (whole-keeps ps s)

flip : Bool → Bool
flip true  = false
flip false = true

flip-back : ∀ a b → flip a ≡ flip b → a ≡ b
flip-back true  true  _ = refl
flip-back false false _ = refl
flip-back true  false ()
flip-back false true  ()

odd : Nat → Bool
odd zero    = false
odd (suc n) = flip (odd n)

one-more : ∀ n k → odd (n + suc k) ≡ flip (odd (n + k))
one-more zero    k = refl
one-more (suc n) k = cong flip (one-more n k)

lifted-are-even : ∀ n k → odd (n + k) ≡ odd k → odd n ≡ false
lifted-are-even n zero    same = trans (sym (plus-none n)) same
  where plus-none : ∀ n → odd (n + zero) ≡ odd n
        plus-none zero    = refl
        plus-none (suc n) = cong flip (plus-none n)
lifted-are-even n (suc k) same =
  lifted-are-even n k (flip-back _ _ (trans (sym (one-more n k)) same))

module Idle {Turn Thing : Set} (act : Turn → Thing → Thing)
            (_then_ : Turn → Turn → Turn)
            (one-by-one : ∀ s t x → act (s then t) x ≡ act t (act s x)) where

  Nothing-notices : Turn → Set
  Nothing-notices t = ∀ x → act t x ≡ x

  same-deed : ∀ s t → Nothing-notices t → ∀ x → act (s then t) x ≡ act s x
  same-deed s t idle x = trans (one-by-one s t x) (idle (act s x))

  idle-then-idle : ∀ s t → Nothing-notices s → Nothing-notices t →
                   Nothing-notices (s then t)
  idle-then-idle s t is it x = trans (same-deed s t it x) (is x)

  bunch : Turn → List Thing → List Thing
  bunch t []       = []
  bunch t (x ∷ xs) = act t x ∷ bunch t xs

  bunches-do-not-notice : ∀ t → Nothing-notices t → ∀ xs → bunch t xs ≡ xs
  bunches-do-not-notice t idle []       = refl
  bunches-do-not-notice t idle (x ∷ xs) =
    trans (cong (_∷ bunch t xs) (idle x))
          (cong (x ∷_) (bunches-do-not-notice t idle xs))
