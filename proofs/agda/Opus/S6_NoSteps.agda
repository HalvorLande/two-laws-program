{-# OPTIONS --safe --without-K #-}

-- Sprint 6, turn 5. A life measured by how much changes, and not counted in steps.
-- Moments may lie in any order here: like whole numbers, like the points of a line, or otherwise.
--
--   comes-to-rest   the room so far cannot always have been smaller still, however the moments lie
--   even-pace       under one rule, a stretch changes a thing by the same amount wherever the stretch lies
--   goes-with       ... and the amounts of two stretches that follow each other are those of the two by themselves
--   from-one        every settled start is where some lossless act leads that begins with one way to be
--   same-after      ... and from then on every question has the same answer
module Opus.S6_NoSteps where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Opus.S2_AreaLaw using (sym; trans; cong)
open import Opus.S2_MustAnswer using (⊥; pred; _≤_; +assoc; +comm)

-- ---------------------------------------------------------- 1. any moments at all

module _ (Moment : Set) (Before : Moment → Moment → Set) (so-far : Moment → Nat) where

  Smaller : Moment → Moment → Set
  Smaller e m = Σ Nat λ k → so-far e + suc k ≡ so-far m

  comes-to-rest : (∀ m → Σ Moment λ e → Σ (Before e m) λ _ → Smaller e m) → Moment → ⊥
  comes-to-rest always now = look (so-far now) now (0 , trans (+comm (so-far now) 0) refl)
    where
    +suc : ∀ a b → a + suc b ≡ suc (a + b)
    +suc zero b = refl
    +suc (suc a) b = cong suc (+suc a b)
    no : ∀ a d → a + suc d ≡ 0 → ⊥
    no zero d ()
    no (suc a) d ()
    zero-sum : ∀ a b → a + b ≡ 0 → a ≡ 0
    zero-sum zero b e = refl
    zero-sum (suc a) b ()
    look : ∀ most m → so-far m ≤ most → ⊥
    look most m (d , p) with always m
    look zero m (d , p) | e , _ , k , q = no (so-far e) k (trans q (zero-sum (so-far m) d p))
    -- so-far e + suc k = so-far m and so-far m + d = suc most, so so-far e + (k + d) = most
    look (suc most) m (d , p) | e , _ , k , q = look most e (k + d , cong pred
      (trans (sym (+suc (so-far e) (k + d)))
      (trans (sym (+assoc (so-far e) (suc k) d)) (trans (cong (_+ d) q) p))))

-- ---------------------------------------------------------- 2. one rule for all moments

module _ {State Stretch Amount : Set}
         (go : Stretch → State → State)
         (one-rule : ∀ s t x → go s (go t x) ≡ go t (go s x))
         (told-apart : State → State → Amount)
         (lossless : ∀ s x y → told-apart (go s x) (go s y) ≡ told-apart x y) where

  even-pace : ∀ t s x → told-apart (go t x) (go s (go t x)) ≡ told-apart x (go s x)
  even-pace t s x = trans (cong (told-apart (go t x)) (one-rule s t x)) (lossless t x (go s x))

  goes-with : (_⊕_ : Amount → Amount → Amount) → ∀ s t x →
              told-apart x (go s x) ⊕ told-apart (go s x) (go t (go s x)) ≡ told-apart x (go s x) ⊕ told-apart x (go t x)
  goes-with _⊕_ s t x = cong (told-apart x (go s x) ⊕_) (even-pace s t x)

-- ---------------------------------------------------------- 3. a settled start

data One : Set where
  only : One

from-one : {Room : Set} (start : Room) → Σ (One → Room) λ act → Σ (act only ≡ start) λ _ → ∀ i j → act i ≡ act j → i ≡ j
from-one start = (λ _ → start) , refl , λ { only only _ → refl }

same-after : {Room Answer Moment : Set} (later : Moment → Room → Room) (ask : Room → Answer) (start : Room) →
             ∀ t → ask (later t (fst (from-one start) only)) ≡ ask (later t start)
same-after later ask start t = refl
