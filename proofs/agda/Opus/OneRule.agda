{-# OPTIONS --safe --without-K #-}

-- Steps 6 to 8, line by line: why everything weighs by one and the same rule
-- (collab message 085).
--
-- Two pieces A and B collide gently. Whatever is kept in all such collisions
-- changes with momentum so that
--
--   (rule of A) - (rule of B) = factor(A, B) x (velocity of A - velocity of B).
--
-- At first each pair could have its own factor.
--
--   1. Three pieces whose velocities form a triangle have one common factor,
--      because the three differences must add up. Three velocities on one
--      line would not do.
--   2. If everything collides with light, and any three different light rays
--      form a triangle, there is one factor for the whole world.
--   3. If a rule that respects sums turns every light ray into a multiple of
--      itself, it is the same multiple for all of them.
--
-- Assumed as input: that the collisions happen and what is kept in them.
-- That is physics and argued in the message.
module Opus.OneRule where

open import Agda.Builtin.Nat using (Nat; _+_; _*_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import LawV2.SelfContainmentGenerativity
  using (¬_; _×_; _,_; _⊎_; inl; inr; cong; sym; trans)

------------------------------------------------------------------------
-- 1. One triangle

module _ {Number Arrow : Set} (_⊕_ : Arrow → Arrow → Arrow) (_·_ : Number → Arrow → Arrow)
  (stretch-sum : ∀ a u w → a · (u ⊕ w) ≡ (a · u) ⊕ (a · w))
  where

  -- two arrows that do not lie on one line: a sum of multiples fixes the multiples
  Triangle : Arrow → Arrow → Set
  Triangle u w = ∀ {a b a' b'} → (a · u) ⊕ (b · w) ≡ (a' · u) ⊕ (b' · w) → (a ≡ a') × (b ≡ b')

  -- from A to B is u, from B to C is w, so from A to C is u ⊕ w
  one-factor : ∀ {u w ab bc ac} → Triangle u w → ac · (u ⊕ w) ≡ (ab · u) ⊕ (bc · w) → (ac ≡ ab) × (ac ≡ bc)
  one-factor {u} {w} {ac = ac} open-triangle closes = open-triangle (trans (sym (stretch-sum ac u w)) closes)

  -- 3. Light rays u and w, and a third ray u ⊕ w. A rule that respects sums
  --    and stretches each of them stretches them alike.
  one-multiple : (rule : Arrow → Arrow) → (∀ u w → rule (u ⊕ w) ≡ rule u ⊕ rule w) →
    ∀ {u w a b c} → Triangle u w → rule u ≡ a · u → rule w ≡ b · w → rule (u ⊕ w) ≡ c · (u ⊕ w) → (c ≡ a) × (c ≡ b)
  one-multiple rule sums {u} {w} {a} open-triangle at-u at-w at-both =
    one-factor open-triangle
      (trans (sym at-both) (trans (sums u w) (trans (cong (_⊕ rule w) at-u) (cong ((a · u) ⊕_) at-w))))

-- On one line the three factors may differ: 2 x (1 + 1) = 1 x 1 + 3 x 1.
on-a-line : (2 * (1 + 1) ≡ 1 * 1 + 3 * 1) × ¬ (2 ≡ 1)
on-a-line = refl , λ ()

------------------------------------------------------------------------
-- 2. The whole world

module _ {Piece Number : Set} (Light : Piece → Set) (factor : Piece → Piece → Number)
  (either-way : ∀ a b → factor a b ≡ factor b a)
  -- what part 1 gives for every triangle of velocities
  (Corners : Piece → Piece → Piece → Set)
  (triangle : ∀ {a b c} → Corners a b c → (factor a c ≡ factor a b) × (factor a c ≡ factor b c))
  -- light has the same speed in all directions, so its velocities lie on a sphere
  (Different : Piece → Piece → Set)
  (same-or-different : ∀ a b → (a ≡ b) ⊎ Different a b)
  (on-the-sphere : ∀ {a b c} → Light a → Light b → Light c → Different a b → Different b c → Different a c → Corners a b c)
  -- for every piece and every ray of light there is a second ray that completes a triangle
  (second-ray : ∀ a l → Light l → Σ Piece λ m → Light m × (Different l m × Corners a l m))
  where

  private
    -- two pairs of rays that share one ray
    shared : ∀ {l m n} → Light l → Light m → Light n → Different l m → Different l n → factor l m ≡ factor l n
    shared {l} {m} {n} light-l light-m light-n l-m l-n with same-or-different m n
    ... | inl refl = refl
    ... | inr m-n with triangle (on-the-sphere light-l light-m light-n l-m m-n l-n)
    ...   | same , _ = sym same

  rays-agree : ∀ {l m l' m'} → Light l → Light m → Light l' → Light m' →
    Different l m → Different l' m' → factor l m ≡ factor l' m'
  rays-agree {l} {m} {l'} {m'} light-l light-m light-l' light-m' l-m l'-m' with same-or-different l l'
  ... | inl refl = shared light-l light-m light-m' l-m l'-m'
  ... | inr l-l' with same-or-different l' l
  ...   | inl refl = shared light-l light-m light-m' l-m l'-m'
  ...   | inr l'-l = trans (shared light-l light-m light-l' l-m l-l')
                       (trans (either-way l l') (shared light-l' light-l light-m' l'-l l'-m'))

  one-rule : ∀ {a b l m} → Light l → Light m → factor a l ≡ factor b m
  one-rule {a} {b} {l} {m} light-l light-m with second-ray a l light-l | second-ray b m light-m
  ... | n , light-n , l-n , with-a | k , light-k , m-k , with-b with triangle with-a | triangle with-b
  ...   | a-n , a-n' | b-k , b-k' =
    trans (trans (sym a-n) a-n') (trans (rays-agree light-l light-n light-m light-k l-n m-k) (trans (sym b-k') b-k))
