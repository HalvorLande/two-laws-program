{-# OPTIONS --safe --without-K #-}

-- Sprint 3, turn 19. One geometry for the edges of all rooms.
--
-- Numbers that need not commute: a, b are the areas of two edges, k, l what the two rooms cost,
-- and a + k, b + l the readings of the two clocks. (Only sums, products and cancelling are used.)
--
--   opposite        if the clocks commute, and each area commutes with the matter of the other room,
--                   then a b + k l = b a + l k: the areas fail to commute just as the rooms do, with the opposite sign
--   something-gives if the areas commute as well, the rooms must
--   by-variables    a room that is a sum over the variables of the geometry is disturbed by at most the sum
--                   over the variables. The number of rooms does not enter
module Opus.S3_OneGeometry where

open import Agda.Builtin.Nat using (Nat; zero; suc) renaming (_+_ to _+ℕ_; _*_ to _*ℕ_)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Opus.S2_AreaLaw using (sym; trans; cong; cong₂)
open import Opus.S2_MustAnswer using (_≤_; +assoc; +comm)

module Unordered (Q : Set) (_+_ _*_ : Q → Q → Q)
  (assoc : ∀ x y z → (x + y) + z ≡ x + (y + z))
  (comm : ∀ x y → x + y ≡ y + x)
  (cancel : ∀ x {y z} → x + y ≡ x + z → y ≡ z)
  (left : ∀ x y z → x * (y + z) ≡ (x * y) + (x * z))
  (right : ∀ x y z → (x + y) * z ≡ (x * z) + (y * z)) where

  private
    -- (p + q) + (r + s) = (q + r) + (p + s)
    sort : ∀ p q r s → (p + q) + (r + s) ≡ (q + r) + (p + s)
    sort p q r s = trans (cong (_+ (r + s)) (comm p q)) (trans (assoc q p (r + s))
      (trans (cong (q +_) (trans (sym (assoc p r s)) (trans (cong (_+ s) (comm p r)) (assoc r p s)))) (sym (assoc q r (p + s)))))

    open-up : ∀ x y z w → (x + y) * (z + w) ≡ ((x * w) + (y * z)) + ((x * z) + (y * w))
    open-up x y z w = trans (right x y (z + w)) (trans (cong₂ _+_ (left x z w) (left y z w)) (sort (x * z) (x * w) (y * z) (y * w)))

  opposite : ∀ a k b l → (a + k) * (b + l) ≡ (b + l) * (a + k) → a * l ≡ l * a → k * b ≡ b * k
    → (a * b) + (k * l) ≡ (b * a) + (l * k)
  opposite a k b l clocks al kb = cancel ((b * k) + (l * a))
    (trans (cong (_+ ((a * b) + (k * l))) (trans (comm (b * k) (l * a)) (cong₂ _+_ (sym al) (sym kb))))
      (trans (sym (open-up a k b l)) (trans clocks (open-up b l a k))))

  something-gives : ∀ a k b l → (a + k) * (b + l) ≡ (b + l) * (a + k) → a * l ≡ l * a → k * b ≡ b * k
    → a * b ≡ b * a → k * l ≡ l * k
  something-gives a k b l clocks al kb ab = cancel (a * b) (trans (opposite a k b l clocks al kb) (cong (_+ (l * k)) (sym ab)))

-- A variable of the geometry: how much it disturbs at most, and its weight in a given room (at most one).
total : List Nat → Nat
total [] = 0
total (x ∷ xs) = x +ℕ total xs

data Within : List Nat → List Nat → Set where
  none : Within [] []
  more : ∀ {x y xs ys} → x ≤ y → Within xs ys → Within (x ∷ xs) (y ∷ ys)

private
  swap : ∀ a b c d → (a +ℕ b) +ℕ (c +ℕ d) ≡ (a +ℕ c) +ℕ (b +ℕ d)
  swap a b c d = trans (+assoc a b (c +ℕ d)) (trans (cong (a +ℕ_) (trans (sym (+assoc b c d))
    (trans (cong (_+ℕ d) (+comm b c)) (+assoc c b d)))) (sym (+assoc a c (b +ℕ d))))

  add : ∀ {x y u v} → x ≤ y → u ≤ v → (x +ℕ u) ≤ (y +ℕ v)
  add {x} {y} {u} {v} (d , p) (e , q) = d +ℕ e , trans (swap x u d e) (cong₂ _+ℕ_ p q)

by-variables : ∀ (Room : Set) (disturbs : Room → List Nat) (variables : List Nat)
  → (∀ r → Within (disturbs r) variables) → ∀ r → total (disturbs r) ≤ total variables
by-variables Room disturbs variables each r = go (each r)
  where
  go : ∀ {xs ys} → Within xs ys → total xs ≤ total ys
  go none = 0 , refl
  go (more p w) = add p (go w)
