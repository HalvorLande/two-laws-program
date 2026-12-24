{-# OPTIONS --safe --without-K #-}

-- Sprint 6, turn 31. How many ways go up over a line, and how many come down.
--
-- A room can be in many ways. Each way has a size. The line lies at one size. `low w` says that the way w lies below it.
-- The rule f takes each way to a way. All ways count alike.
--
--   up-and-down    ways up  =  ways down + new ways below the line.
--                  It needs only that the ways below the line are the same before and after,
--                  and that each of them has come from one way, or is new.
--   in-balance     if none is new, as many go up as come down
--   same-ways      so it is if the rule only shuffles finitely many ways
--
-- What is not here: that sizes change in small pieces, and what follows for the growth. That is on the page, and in a script.
module Opus.S6_Balance where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Opus.S2_AreaLaw using (sym; trans; cong)
open import Opus.S2_MustAnswer using (+assoc)

private
  +suc : ∀ a b → a + suc b ≡ suc (a + b)
  +suc zero b = refl
  +suc (suc a) b = cong suc (+suc a b)

  back : ∀ {a b} → suc a ≡ suc b → a ≡ b
  back refl = refl

  drop : ∀ s {a b} → s + a ≡ s + b → a ≡ b
  drop zero e = e
  drop (suc s) e = drop s (back e)

one : Bool → Nat
one true = 1
one false = 0

module _ {Way : Set} (low : Way → Bool) where

  count : List Way → Nat
  count [] = 0
  count (w ∷ ws) = one (low w) + count ws

module _ {Way : Set} (low : Way → Bool) (f : Way → Way) where

  then : List Way → List Way
  then [] = []
  then (w ∷ ws) = f w ∷ then ws

  leaves enters stays : Bool → Bool → Nat
  leaves true false = 1
  leaves _ _ = 0
  enters false true = 1
  enters _ _ = 0
  stays true true = 1
  stays _ _ = 0

  up down still : List Way → Nat
  up [] = 0
  up (w ∷ ws) = leaves (low w) (low (f w)) + up ws
  down [] = 0
  down (w ∷ ws) = enters (low w) (low (f w)) + down ws
  still [] = 0
  still (w ∷ ws) = stays (low w) (low (f w)) + still ws

  -- before the step, what is below the line stays there or goes up
  before : ∀ ws → count low ws ≡ still ws + up ws
  before [] = refl
  before (w ∷ ws) with low w | low (f w)
  ... | true  | true  = cong suc (before ws)
  ... | true  | false = trans (cong suc (before ws)) (sym (+suc (still ws) (up ws)))
  ... | false | true  = before ws
  ... | false | false = before ws

  -- after it, what is below the line was there or came down
  after : ∀ ws → count low (then ws) ≡ still ws + down ws
  after [] = refl
  after (w ∷ ws) with low w | low (f w)
  ... | true  | true  = cong suc (after ws)
  ... | true  | false = after ws
  ... | false | true  = trans (cong suc (after ws)) (sym (+suc (still ws) (down ws)))
  ... | false | false = after ws

  -- `new` are the ways that have come from none
  up-and-down : ∀ ws new → count low ws ≡ count low (then ws) + count low new →
                up ws ≡ down ws + count low new
  up-and-down ws new e =
    drop (still ws)
      (trans (sym (before ws))
        (trans e
          (trans (cong (λ n → n + count low new) (after ws))
                 (+assoc (still ws) (down ws) (count low new)))))

  in-balance : ∀ ws → count low ws ≡ count low (then ws) → up ws ≡ down ws
  in-balance ws e =
    drop (still ws) (trans (sym (before ws)) (trans e (after ws)))

  -- ---------------------------------------------------------- shuffling
  data Shuffled : List Way → List Way → Set where
    done  : Shuffled [] []
    same  : ∀ w {us vs} → Shuffled us vs → Shuffled (w ∷ us) (w ∷ vs)
    swap  : ∀ v w {us} → Shuffled (v ∷ w ∷ us) (w ∷ v ∷ us)
    twice : ∀ {us vs ws} → Shuffled us vs → Shuffled vs ws → Shuffled us ws

  as-many : ∀ {us vs} → Shuffled us vs → count low us ≡ count low vs
  as-many done = refl
  as-many (same w s) = cong (λ n → one (low w) + n) (as-many s)
  as-many (swap v w {us}) with low v | low w
  ... | true  | true  = refl
  ... | true  | false = refl
  ... | false | true  = refl
  ... | false | false = refl
  as-many (twice s t) = trans (as-many s) (as-many t)

  same-ways : ∀ ws → Shuffled ws (then ws) → up ws ≡ down ws
  same-ways ws s = in-balance ws (as-many s)
