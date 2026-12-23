{-# OPTIONS --safe --without-K #-}

-- Sprint 4, turn 11. One geometry behind all rooms at all moments.
--
-- Edges are numbered by two counts, one for each direction of light. Going one step along the first
-- changes the area by r i j, along the second by u i j.
--
--   any-road       if the two ways round every small square agree, then every road from the same start
--                  to the same end gives the same change. So the areas of all edges come from one function
--   only-if        and if every road agrees, so does every small square: nothing less will do
--   own-time       what is in a room does not change under the room's own clock, because the clock is made of
--                  the room and of the other side, and the two do not touch
module Opus.S4_AnyRoad where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Opus.S2_AreaLaw using (sym; trans; cong; cong₂)
open import Opus.S2_MustAnswer using (+0; +assoc; +comm)

module Roads (r u : Nat → Nat → Nat) where

  data Road : Nat → Nat → Nat → Nat → Set where
    end   : ∀ {i j} → Road i j i j
    along : ∀ {i j k l} → Road (suc i) j k l → Road i j k l
    up    : ∀ {i j k l} → Road i (suc j) k l → Road i j k l

  change : ∀ {i j k l} → Road i j k l → Nat
  change end = 0
  change (along {i} {j} p) = r i j + change p
  change (up {i} {j} p) = u i j + change p

  Square : Set
  Square = ∀ i j → r i j + u (suc i) j ≡ u i j + r i (suc j)

  -- First all steps along, then all steps up.
  row : Nat → Nat → Nat → Nat
  row zero i j = 0
  row (suc n) i j = r i j + row n (suc i) j

  column : Nat → Nat → Nat → Nat
  column zero i j = 0
  column (suc m) i j = u i j + column m i (suc j)

  data Counted : Nat → Nat → Nat → Nat → Nat → Nat → Set where
    stop : ∀ {i j} → Counted 0 0 i j i j
    a+   : ∀ {n m i j k l} → Counted n m (suc i) j k l → Counted (suc n) m i j k l
    u+   : ∀ {n m i j k l} → Counted n m i (suc j) k l → Counted n (suc m) i j k l

  road : ∀ {n m i j k l} → Counted n m i j k l → Road i j k l
  road stop = end
  road (a+ p) = along (road p)
  road (u+ p) = up (road p)

  shift : Nat → Nat → Nat
  shift zero i = i
  shift (suc n) i = shift n (suc i)

  private
    swap : ∀ a b c → a + (b + c) ≡ b + (a + c)
    swap a b c = trans (sym (+assoc a b c)) (trans (cong (_+ c) (+comm a b)) (+assoc b a c))

    -- One step up may be taken before a whole row instead of after it.
    past : Square → ∀ n i j → row n i j + u (shift n i) j ≡ u i j + row n i (suc j)
    past sq zero i j = sym (+0 (u i j))
    past sq (suc n) i j =
      trans (+assoc (r i j) (row n (suc i) j) (u (shift n (suc i)) j))
      (trans (cong (r i j +_) (past sq n (suc i) j))
      (trans (sym (+assoc (r i j) (u (suc i) j) (row n (suc i) (suc j))))
      (trans (cong (_+ row n (suc i) (suc j)) (sq i j))
             (+assoc (u i j) (r i (suc j)) (row n (suc i) (suc j))))))

  standard : Square → ∀ {n m i j k l} (p : Counted n m i j k l)
    → change (road p) ≡ row n i j + column m (shift n i) j
  standard sq stop = refl
  standard sq (a+ {n} {m} {i} {j} p) = trans (cong (r i j +_) (standard sq p))
    (sym (+assoc (r i j) (row n (suc i) j) (column m (shift n (suc i)) j)))
  standard sq (u+ {n} {m} {i} {j} p) = trans (cong (u i j +_) (standard sq p))
    (trans (sym (+assoc (u i j) (row n i (suc j)) (column m (shift n i) (suc j))))
    (trans (cong (_+ column m (shift n i) (suc j)) (sym (past sq n i j)))
           (+assoc (row n i j) (u (shift n i) j) (column m (shift n i) (suc j)))))

  any-road : Square → ∀ {n m i j k l} (p q : Counted n m i j k l) → change (road p) ≡ change (road q)
  any-road sq p q = trans (standard sq p) (sym (standard sq q))

  only-if : (∀ {n m i j k l} (p q : Counted n m i j k l) → change (road p) ≡ change (road q)) → Square
  only-if same i j = trans (cong (r i j +_) (sym (+0 (u (suc i) j))))
    (trans (same (a+ (u+ stop)) (u+ (a+ stop))) (cong (u i j +_) (+0 (r i (suc j)))))

-- k is what the room costs, o what the other side costs. The order of k and o does not matter, so
-- k and the clock k + o may be asked in either order. (The sign of o plays no part.)
own-time : ∀ (Q : Set) (_⊕_ _⊗_ : Q → Q → Q)
  → (∀ x y z → x ⊗ (y ⊕ z) ≡ (x ⊗ y) ⊕ (x ⊗ z)) → (∀ x y z → (x ⊕ y) ⊗ z ≡ (x ⊗ z) ⊕ (y ⊗ z))
  → ∀ k o → k ⊗ o ≡ o ⊗ k → k ⊗ (k ⊕ o) ≡ (k ⊕ o) ⊗ k
own-time Q _⊕_ _⊗_ left right k o apart = trans (left k k o) (trans (cong ((k ⊗ k) ⊕_) apart) (sym (right k o k)))
