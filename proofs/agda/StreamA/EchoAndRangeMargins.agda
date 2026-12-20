{-# OPTIONS --safe --without-K #-}

module StreamA.EchoAndRangeMargins where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import LawV2.SelfContainmentGenerativity using (⊥; _≤_; _<_; z≤n; s≤s; ≤-refl; ≤-trans)

-- The algebraic identity and the two monomial bounds are explicit inputs.
-- G = 15 a² F.  B = 8 a² b e4, U = 10 a² b e4, V = 12 a² b e4.
-- X = 30 a e3 e4, Y = 30 a³ e5, E = 15 e4² + 30 a² e6.
pad : ∀ a {b c} → b ≤ c → a + b ≤ a + c
pad zero p = p
pad (suc a) p = s≤s (pad a p)

cancel : ∀ a {b c} → a + b ≤ a + c → b ≤ c
cancel zero p = p
cancel (suc a) (s≤s p) = cancel a p

weaken : ∀ {a b} → a ≤ b → a ≤ suc b
weaken z≤n = z≤n
weaken (s≤s p) = s≤s (weaken p)

both : ∀ {a b c d} → a ≤ b → c ≤ d → a + c ≤ b + d
both {b = zero} z≤n q = q
both {b = suc b} z≤n q = weaken (both {b = b} z≤n q)
both (s≤s p) q = s≤s (both p q)

extend : ∀ a b → a ≤ a + b
extend zero b = z≤n
extend (suc a) b = s≤s (extend a b)

score-floor : ∀ G B U V X Y E →
  X ≤ U → Y ≤ V → (X + Y) + G ≡ (U + V) + (B + E) → B ≤ G
score-floor G B U V X Y E px py ident =
  cancel (X + Y) bound
  where
    bound : (X + Y) + B ≤ (X + Y) + G
    bound rewrite ident = both (both px py) (extend B E)

absurd : ∀ {n} → n < n → ⊥
absurd {suc n} (s≤s p) = absurd p

-- Integer units after clearing a common denominator.
exclude-four : ∀ {G B cap} → B ≤ G → G ≤ cap → cap < B → ⊥
exclude-four floor upper gap = absurd (≤-trans gap (≤-trans floor upper))

-- Pairwise overlap requires a true separation of at most twice the radius.
no-overlap : ∀ lo hi radius obs →
  hi ≤ obs + radius → obs ≤ lo + radius →
  ((lo + radius) + radius) < hi → ⊥
no-overlap lo hi r obs p q gap =
  absurd (≤-trans gap (≤-trans p (both q ≤-refl)))

-- Elementary monomial counts for 2 e2 e4 ≥ 5 e1 e5.
disjoint : 5 * 6 ≤ 2 * 15
disjoint = ≤-refl

one-shared : 5 * 1 ≤ 2 * 4
one-shared = s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))

two-shared : 5 * 0 ≤ 2 * 1
two-shared = z≤n

-- At fiber ratio squared 5/12 a two-level lift can be equilateral.
fiber-boundary : 7 + 5 ≡ 12
fiber-boundary = refl
