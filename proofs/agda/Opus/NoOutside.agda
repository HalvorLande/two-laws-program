{-# OPTIONS --safe --without-K #-}

-- Facts in a world that has only one state (message 053).
--
--   1. If the whole world has a single state, no choice can be settled in
--      that state. Nor can it be settled in anything that is a function of
--      that state, for example in the state of a part of the world.
--   2. So facts of such a world are not properties of the world. They can
--      be facts at a place in its history. Example: the places are the
--      records made so far. Every place leaves two continuations open, and
--      continuations that differ never lead to the same place again.
--   3. A viewpoint that can tell apart K situations settles at most
--      log2 K choices, however large the world is.
--
-- What this does not show: that a closed world has a single state. That
-- comes from the sharpened C-short (message 051), outside this file.
module Opus.NoOutside where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Unit using (⊤; tt)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.SelfContainmentGenerativity
  using (⊥; ⊥-elim; ¬_; _×_; _,_; inl; inr; cong; sym; trans; _≤_; z≤n; s≤s; _<_; Fin; fin-inj-le)
open import Opus.OpenEnded using (pow; Choices; word; all-different)
open import Opus.SealedBox using (module Box)
import Wall1.DiscreteGrowth as D

private
  same≤ : ∀ {n} → n ≤ n
  same≤ {zero} = z≤n
  same≤ {suc n} = s≤s same≤

  true≢false : ¬ (true ≡ false)
  true≢false ()

------------------------------------------------------------------------
-- 1. One state settles nothing

module _ {State : Set} (start : State) (step : Nat → Bool → State → State) (Open : Nat → Bool) where
  open Box start step Open

  -- What anyone can read off from the state of the world.
  SettledIn : {View : Set} → (State → View) → Set
  SettledIn view = ∀ f g n → Open n ≡ true → ¬ (f n ≡ g n) → ∀ m → n < m → ¬ (view (run f m) ≡ view (run g m))

  one-state-settles-nothing : (∀ s t → s ≡ t) → ∀ {View : Set} (view : State → View) →
                              ∀ n → Open n ≡ true → ¬ SettledIn view
  one-state-settles-nothing single view n open-now settled =
    settled (λ _ → true) (λ _ → false) n open-now true≢false (suc n) same≤ (cong view (single _ _))

  -- 3. A finite viewpoint settles few choices.
  few-for-a-viewpoint : ∀ {K} (view : State → Fin K) → SettledIn view → ∀ T → pow (made T) ≤ K
  few-for-a-viewpoint {K} view settled T = fin-inj-le name name-inj
    where
    play : Fin (pow (made T)) → Choices
    play i n = word (made T) i (made n)
    name : Fin (pow (made T)) → Fin K
    name i = view (run (play i) T)
    name-inj : ∀ {i j} → name i ≡ name j → i ≡ j
    name-inj {i} {j} e with D.fin-eq i j
    ... | inl same = same
    ... | inr ne with all-different (made T) i j ne
    ...   | p , lt , differ with moment T p lt
    ...     | n , before , open-now , refl = ⊥-elim (settled (play i) (play j) n open-now differ T before e)

------------------------------------------------------------------------
-- 2. Facts at a place

-- The whole world: a single state.
World : Set
World = ⊤

only-one : ∀ (s t : World) → s ≡ t
only-one tt tt = refl

-- A place in its history: the records made so far, the latest first.
Place : Set
Place = List Bool

_after_ : List Bool → Place → Place
[] after p = p
(x ∷ more) after p = x ∷ (more after p)

private
  size : Place → Nat
  size [] = 0
  size (_ ∷ p) = suc (size p)

  tail-eq : ∀ {x y : Bool} {p q} → (x ∷ p) ≡ (y ∷ q) → p ≡ q
  tail-eq refl = refl

  head-eq : ∀ {x y : Bool} {p q} → (x ∷ p) ≡ (y ∷ q) → x ≡ y
  head-eq refl = refl

  irreflexive : ∀ {n} → ¬ (suc n ≤ n)
  irreflexive (s≤s p) = irreflexive p

  grows : ∀ more p → size p ≤ size (more after p)
  grows [] p = same≤
  grows (_ ∷ more) p = up (grows more p)
    where
    up : ∀ {m n} → m ≤ n → m ≤ suc n
    up z≤n = z≤n
    up (s≤s le) = s≤s (up le)

  -- No place comes after a longer version of itself.
  not-before : ∀ more c p → ¬ (p ≡ (more after (c ∷ p)))
  not-before more c p e = irreflexive (fits (cong size e) (grows more (c ∷ p)))
    where
    fits : ∀ {m n k} → m ≡ n → k ≤ n → k ≤ m
    fits refl le = le

-- Both continuations are there, and they never meet again.
settled-at-a-place : ∀ p {b c} → ¬ (b ≡ c) → ∀ more other → ¬ ((more after (b ∷ p)) ≡ (other after (c ∷ p)))
settled-at-a-place p differ [] [] e = differ (head-eq e)
settled-at-a-place p {c = c} differ [] (_ ∷ other) e = not-before other c p (tail-eq e)
settled-at-a-place p {b = b} differ (_ ∷ more) [] e = not-before more b p (sym (tail-eq e))
settled-at-a-place p differ (_ ∷ more) (_ ∷ other) e = settled-at-a-place p differ more other (tail-eq e)

-- One world, many facts.
both-at-once : (∀ (s t : World) → s ≡ t) ×
               (∀ (p : Place) more other → ¬ ((more after (true ∷ p)) ≡ (other after (false ∷ p))))
both-at-once = only-one , λ p → settled-at-a-place p true≢false
