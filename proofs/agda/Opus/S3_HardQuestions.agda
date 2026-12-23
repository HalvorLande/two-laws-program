{-# OPTIONS --safe --without-K #-}

-- Sprint 3, turn 23. What a hostile reader asks about the edge, the light cone and dark energy.
--
--   bits-outside         the rest has room for all that is open in the room: a room of n bits, of which some are settled,
--                        leaves at least the other bits outside
--   all-settled          so nothing is outside only if every bit of the room is settled
--   limit-needs-error    a world where speeds add, up to a limit, must treat moving viewpoints unlike,
--                        by at least (own travel) / (size of the room)
--   small-error-excludes ... so if the error is smaller than that, there is no such world
--   one-piece            a second piece of space that touches nothing has one state
--   no-last-moment       if all moments are alike and one is not the last, then none is
--   outgrows             a room that grows at every moment has no largest size
module Opus.S3_HardQuestions where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Opus.S2_AreaLaw using (sym; trans; cong; cong₂)
open import Opus.S2_MustAnswer using (⊥; _≤_; +assoc; +comm; spread)
open import Opus.S3_LooseWorlds using (one-state)

private
  _then_ : ∀ {a b c} → a ≤ b → b ≤ c → a ≤ c
  _then_ {a} (d , p) (e , q) = d + e , trans (sym (+assoc a d e)) (trans (cong (_+ e) p) q)

  *zero : ∀ a → a * 0 ≡ 0
  *zero zero = refl
  *zero (suc a) = *zero a

  swap : ∀ a b c → a + (b + c) ≡ b + (a + c)
  swap a b c = trans (sym (+assoc a b c)) (trans (cong (_+ c) (+comm a b)) (+assoc b a c))

  *suc : ∀ a b → a * suc b ≡ a + a * b
  *suc zero b = refl
  *suc (suc a) b = cong suc (trans (cong (b +_) (*suc a b)) (swap b a (a * b)))

  *comm : ∀ a b → a * b ≡ b * a
  *comm zero b = sym (*zero b)
  *comm (suc a) b = trans (cong (b +_) (*comm a b)) (sym (*suc b a))

  *assoc : ∀ a b c → (a * b) * c ≡ a * (b * c)
  *assoc zero b c = refl
  *assoc (suc a) b c = trans (*comm (b + a * b) c) (trans (spread c b (a * b))
    (cong₂ _+_ (*comm c b) (trans (*comm c (a * b)) (*assoc a b c))))

  times : ∀ c {a b} → a ≤ b → (c * a) ≤ (c * b)
  times c {a} (d , p) = c * d , trans (sym (spread c a d)) (cong (c *_) p)

  times' : ∀ c {a b} → a ≤ b → (a * c) ≤ (b * c)
  times' c {a} {b} p with times c p
  ... | d , q = d , trans (cong (_+ d) (*comm a c)) (trans q (*comm c b))

  same : ∀ {a b} → a ≡ b → a ≤ b
  same {a} p = 0 , trans (+comm a 0) p

  too-much : ∀ l k → suc l + k ≡ l → ⊥
  too-much zero k ()
  too-much (suc l) k eq = too-much l k (down eq)
    where
    down : ∀ {a b} → suc a ≡ suc b → a ≡ b
    down refl = refl

-- ---------------------------------------------------------- 1. the edge, counted in bits

-- n: bits of the room. open': those still open. fixed: those settled. out: bits of all the rest.
-- In a settled whole, whatever is open in the room is shared with the rest, so the rest has room for it.
bits-outside : ∀ n open' fixed out → n ≡ open' + fixed → open' ≤ out → n ≤ (out + fixed)
bits-outside n open' fixed out count (d , p) =
  d , trans (cong (_+ d) count) (trans (+assoc open' fixed d) (trans (cong (open' +_) (+comm fixed d))
    (trans (sym (+assoc open' d fixed)) (cong (_+ fixed) p))))

all-settled : ∀ n open' fixed → n ≡ open' + fixed → open' ≤ 0 → n ≤ fixed
all-settled n open' fixed = bits-outside n open' fixed 0

-- ---------------------------------------------------------- 2. how small the error must be

-- u: speed of a viewpoint. V: the limit up to which speeds add. T: how long it goes on. R: size of the room.
-- Someone who moves finds the fastest thing slower one way than the other, by the share u/V.
-- e/N: the largest such share that goes unnoticed. The edge says that V does not get across the room.
limit-needs-error : ∀ u V T R e N → (u * N) ≤ (e * V) → (V * T) ≤ R → ((u * N) * T) ≤ (e * R)
limit-needs-error u V T R e N unnoticed edge = times' T unnoticed then (same (*assoc e V T) then times e edge)

small-error-excludes : ∀ u V T R e N → suc (e * R) ≤ ((u * N) * T) → (V * T) ≤ R → (u * N) ≤ (e * V) → ⊥
small-error-excludes u V T R e N small edge unnoticed with small then limit-needs-error u V T R e N unnoticed edge
... | d , p = too-much (e * R) d p

-- ---------------------------------------------------------- 3. space is in one piece

-- s: openness of the second piece, r: of all the rest. They touch nowhere, so what is open adds up.
one-piece : ∀ s r w n → w ≡ 0 → s + r ≡ w → s ≡ n → n ≡ 0
one-piece = one-state

-- ---------------------------------------------------------- 4. dark energy

no-last-moment : (Last : Nat → Set) → (∀ s t → Last s → Last t) → (Last 0 → ⊥) → ∀ t → Last t → ⊥
no-last-moment Last alike goes-on t last = goes-on (alike t 0 last)

outgrows : (room : Nat → Nat) → (∀ t → suc (room t) ≤ room (suc t)) → ∀ most → (∀ t → room t ≤ most) → ⊥
outgrows room grows most enough with at-least (suc most) then enough (suc most)
  where
  up : ∀ {a b} → a ≤ b → suc a ≤ suc b
  up (d , p) = d , cong suc p
  at-least : ∀ t → t ≤ room t
  at-least zero = room 0 , refl
  at-least (suc t) = up (at-least t) then grows t
... | d , p = too-much most d p
