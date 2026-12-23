{-# OPTIONS --safe --without-K #-}

-- Sprint 2, turn 17. What two sides of a cut can both read.
--
--   shared-is-kept   what can be read from both sides is changed by nothing that
--                    either side does by itself
--   turn-the-rest    in a whole that no change of viewpoint affects, to move one part
--                    is to move the rest the other way
--   same-reading     so what the rest reads fixes how the part answers to every move
--   not-from-afar    a label that is a sum over the pieces of every surface, however
--                    far away, is zero if the pieces fade faster than their number grows
module Opus.S2_TwoSides where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Opus.S2_AreaLaw using (sym; trans; cong; cong₂)
open import Opus.S2_MustAnswer using (⊥; pred; _≤_; +assoc; +comm)

-- ------------------------------------------------------------- shared labels

record Cut : Set₁ where
  field
    State Label Here There : Set
    here : Here → State → State              -- what this side can do
    there : There → State → State            -- what the other side can do
    read-here read-there : State → Label     -- the same quantity, read on each side
    shared : ∀ s → read-here s ≡ read-there s
    -- neither side is before the other, so neither can disturb what the other reads
    apart : ∀ a s → read-there (here a s) ≡ read-there s
    apart′ : ∀ b s → read-here (there b s) ≡ read-here s

module _ (C : Cut) where
  open Cut C

  shared-is-kept : ∀ a s → read-here (here a s) ≡ read-here s
  shared-is-kept a s = trans (shared (here a s)) (trans (apart a s) (sym (shared s)))

  shared-is-kept′ : ∀ b s → read-there (there b s) ≡ read-there s
  shared-is-kept′ b s = trans (sym (shared (there b s))) (trans (apart′ b s) (shared s))

-- ------------------------------------------------------- only relations count

record Whole : Set₁ where
  field
    State Move : Set
    back : Move → Move
    part rest : Move → State → State
    undo : ∀ g s → rest (back g) (rest g s) ≡ s
    separate : ∀ g h s → part g (rest h s) ≡ rest h (part g s)

module _ (W : Whole) where
  open Whole W

  -- A state of the whole that no change of viewpoint affects.
  Relational : State → Set
  Relational s = ∀ g → rest g (part g s) ≡ s

  turn-the-rest : ∀ s → Relational s → ∀ g → part g s ≡ rest (back g) s
  turn-the-rest s r g = trans (sym (undo g (part g s))) (cong (rest (back g)) (r g))

  -- Two such states that the rest cannot tell apart after any of its own moves
  -- cannot be told apart after a move of the part either.
  same-reading : {R : Set} (look : State → R) → ∀ s t → Relational s → Relational t →
    (∀ g → look (rest g s) ≡ look (rest g t)) → ∀ g → look (part g s) ≡ look (part g t)
  same-reading look s t rs rt same g =
    trans (cong look (turn-the-rest s rs g))
      (trans (same (back g)) (sym (cong look (turn-the-rest t rt g))))

-- ------------------------------------------------------------ read from afar

-- A surface at distance r has n r pieces. Each holds at most one part in d r of a
-- unit. The label q is their sum: q * d r is at most n r.
not-from-afar : ∀ q (n d : Nat → Nat) → (∀ r → (q * d r) ≤ n r) → (Σ Nat λ r → suc (n r) ≤ d r) → q ≡ 0
not-from-afar zero n d sum far = refl
not-from-afar (suc q) n d sum (r , j , e) with sum r
... | k , p = absurd (self (j + q * d r + k) (n r) (trans shape p))
  where
  absurd : {A : Set} → ⊥ → A
  absurd ()
  self : ∀ a m → suc (m + a) ≡ m → ⊥
  self a zero ()
  self a (suc m) x = self a m (cong pred x)
  -- d r = suc (n r) + j
  shape : suc (n r + (j + q * d r + k)) ≡ d r + q * d r + k
  shape = trans (cong suc (trans (sym (+assoc (n r) (j + q * d r) k)) (cong (_+ k) (sym (+assoc (n r) j (q * d r))))))
    (cong (λ z → z + q * d r + k) e)
