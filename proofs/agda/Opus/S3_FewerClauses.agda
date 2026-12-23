{-# OPTIONS --safe --without-K #-}

-- Sprint 3, turn 21. Four clauses of the laws that the chain can do without.
--
--   out-of-reach      a settled whole, an even room and two open alternatives: the room is not the whole
--   none-at-once      if something is out of reach, then nothing reaches anyone at the same moment
--   no-way-back       ... and nothing that comes later can come before, as soon as one can move
--   not-all-speeds    ... and not every speed can be added
--   outside-is-one    what no viewpoint can tell apart is the same: so an outside has only one state
--   moved-is-same     ... and to move everything is to move nothing
--   no-ban            the laws cannot forbid that something gets settled
--   nothing-happened  viewpoints also agree in a world where nothing happened (step 3 needs no facts)
module Opus.S3_FewerClauses where

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Opus.S2_AreaLaw using (sym; trans; cong)
open import Opus.S2_MustAnswer using (⊥)
open import Opus.Meeting using (Agree; blank; here; meeting)

private
  not : Set → Set
  not A = A → ⊥

  no-elim : {A : Set} → ⊥ → A
  no-elim ()

-- ---------------------------------------------------------- 1. something stays out of reach

-- odds a: in how many of N cases the alternative a comes out.
-- Settled: one alternative is sure, all others have odds zero. Even: all have the same odds.
Settled : {Alt : Set} → (Alt → Nat) → Set
Settled {Alt} odds = Σ Alt λ a → Σ (not (odds a ≡ 0)) λ _ → ∀ b → not (b ≡ a) → odds b ≡ 0

Even : {Alt : Set} → (Alt → Nat) → Set
Even {Alt} odds = ∀ a b → odds a ≡ odds b

only-one-way : {Alt : Set} (odds : Alt → Nat) → Settled odds → Even odds → ∀ x y → not (x ≡ y) → ⊥
only-one-way odds (a , sure , others) even x y differ =
  neither-is-a (λ x≡a → neither-is-a' (λ y≡a → differ (trans x≡a (sym y≡a))))
  where
  neither-is-a : not (not (x ≡ a))
  neither-is-a n = sure (trans (even a x) (others x n))
  neither-is-a' : not (not (y ≡ a))
  neither-is-a' n = sure (trans (even a y) (others y n))

-- A room is what one viewpoint can ever ask about. Everything: whoever is anywhere can tell it all it finds.
out-of-reach : {Alt : Set} (odds : Alt → Nat) (Everything : Set) → (Everything → Settled odds) →
               Even odds → (Σ Alt λ x → Σ Alt λ y → not (x ≡ y)) → not Everything
out-of-reach odds Everything whole even (x , y , differ) all = only-one-way odds (whole all) even x y differ

-- ---------------------------------------------------------- 2. what can come before

record Reach : Set₁ where
  field
    V : Set                                     -- from one event to another
    _+_ : V → V → V
    nil : V
    back : V → V
    assoc : ∀ a b c → ((a + b) + c) ≡ (a + (b + c))
    right : ∀ a → (a + nil) ≡ a
    undo : ∀ a → (a + back a) ≡ nil
    AtOnce : V → Set                            -- at the same moment
    Before : V → Set                            -- can have reached the viewpoint
    chain : ∀ {a b} → Before a → Before b → Before (a + b)
    -- turns and sums: if one thing at once can reach, then so can all that is at once, and all that is earlier
    Everything : Set
    spread : ∀ {z} → AtOnce z → not (z ≡ nil) → Before z → Everything
    limit : not Everything

module _ (R : Reach) where
  open Reach R

  none-at-once : ∀ {z} → AtOnce z → not (z ≡ nil) → Before z → ⊥
  none-at-once now some before = limit (spread now some before)

  cancel : ∀ p q f → (p + f) ≡ nil → (q + f) ≡ nil → p ≡ q
  cancel p q f a b = trans (sym (right p)) (trans (cong (p +_) (sym (undo f))) (trans (sym (assoc p f (back f)))
    (trans (cong (_+ back f) (trans a (sym b))) (trans (assoc q f (back f)) (trans (cong (q +_) (undo f)) (right q))))))

  -- p and q: the own pasts of two viewpoints that move differently. f: something that comes later.
  no-way-back : ∀ p q f → Before p → Before q → not (p ≡ q) → AtOnce (p + f) → AtOnce (q + f) → not (Before f)
  no-way-back p q f bp bq differ ap aq bf =
    none-at-once' ap (chain bp bf) (λ a → none-at-once' aq (chain bq bf) (λ b → differ (cancel p q f a b)))
    where
    none-at-once' : ∀ {z} → AtOnce z → Before z → not (not (z ≡ nil))
    none-at-once' now before n = none-at-once now n before

  -- If the own past of someone who moves can lie at any place, then everything earlier has reached us.
  not-all-speeds : (Earlier : V → Set) → ((∀ e → Earlier e → Before e) → Everything) →
                   (Speed : Set) (own : Speed → V) → (∀ s → Before (own s)) → not (∀ e → Earlier e → Σ Speed λ s → own s ≡ e)
  not-all-speeds Earlier all Speed own past any = limit (all λ e earlier → move (any e earlier))
    where
    move : ∀ {e} → (Σ Speed λ s → own s ≡ e) → Before e
    move (s , refl) = past s

-- ---------------------------------------------------------- 3. nothing outside

record Pair (A B : Set) : Set where
  constructor _,,_
  field
    inside : A
    outside : B
open Pair

-- Every viewpoint is within. Law 1: what no viewpoint can tell apart is the same.
module _ {In Out View Account : Set} (sees : View → In → Account)
         (same : ∀ (w w' : Pair In Out) → (∀ v → sees v (inside w) ≡ sees v (inside w')) → w ≡ w') where

  outside-is-one : In → ∀ (o o' : Out) → o ≡ o'
  outside-is-one i o o' = cong outside (same (i ,, o) (i ,, o') λ _ → refl)

module _ {World View Account : Set} (sees : View → World → Account)
         (same : ∀ w w' → (∀ v → sees v w ≡ sees v w') → w ≡ w') where

  moved-is-same : (move : World → World) → (∀ v w → sees v (move w) ≡ sees v w) → ∀ w → move w ≡ w
  moved-is-same move unseen w = same (move w) w λ v → unseen v w

-- ---------------------------------------------------------- 4. something gets settled

-- Nothing is ruled out without a ground, and a ground is something settled.
no-ban : {Thing : Set} (IsSettled : Thing → Set) (Banned : Set) → (Banned → Σ Thing IsSettled) →
         not (Σ Thing IsSettled) → not Banned
no-ban IsSettled Banned ground none ban = none (ground ban)

nothing-happened : Agree blank
nothing-happened = meeting here
