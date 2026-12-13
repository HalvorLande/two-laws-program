{-# OPTIONS --safe --cubical --guardedness #-}

module RelationalRadar.Timing where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Empty as Empty using (⊥)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)

-- Comparability is explicit. This is an algebraic detection model, not
-- a construction of decidable comparisons on the synthetic smooth line.
data Sign : Type₀ where
  up down tie : Sign

data Result : Type₀ where
  future past spacelike unknown : Result

decode : Sign → Sign → Result
decode tie _ = unknown
decode up tie = unknown
decode down tie = unknown
decode up up = future
decode down down = past
decode up down = spacelike
decode down up = spacelike

-- No left/right convention is needed.
exchange : (i j : Sign) → decode i j ≡ decode j i
exchange up up = refl
exchange up down = refl
exchange up tie = refl
exchange down up = refl
exchange down down = refl
exchange down tie = refl
exchange tie up = refl
exchange tie down = refl
exchange tie tie = refl

data Tri (U E D : Type₀) : Type₀ where
  rises : U → Tri U E D
  equal : E → Tri U E D
  falls : D → Tri U E D

record Scale : Type₁ where
  field
    T : Type₀
    lt : T → T → Type₀
    compare : (x y : T) → Tri (lt x y) (x ≡ y) (lt y x)
    irrefl : (x : T) → lt x x → ⊥
    chain : {x y z : T} → lt x y → lt y z → lt x z

  le : T → T → Type₀
  le x y = lt x y ⊎ (x ≡ y)

  sign : T → T → Sign
  sign x y with compare x y
  ... | rises _ = up
  ... | equal _ = tie
  ... | falls _ = down

  up-if : (x y : T) → lt x y → sign x y ≡ up
  up-if x y p with compare x y
  ... | rises _ = refl
  ... | equal e = Empty.rec (irrefl y (subst (λ z → lt z y) e p))
  ... | falls q = Empty.rec (irrefl x (chain p q))

  down-if : (x y : T) → lt y x → sign x y ≡ down
  down-if x y p with compare x y
  ... | rises q = Empty.rec (irrefl y (chain p q))
  ... | equal e = Empty.rec (irrefl y (subst (lt y) e p))
  ... | falls _ = refl

  tie-if : (x y : T) → x ≡ y → sign x y ≡ tie
  tie-if x y e with compare x y
  ... | rises p = Empty.rec (irrefl y (subst (λ z → lt z y) e p))
  ... | equal _ = refl
  ... | falls p = Empty.rec (irrefl y (subst (lt y) e p))

  -- Overlapping cells are allowed. A strict gap between the reported
  -- supports certifies a strict order, even with stochastic reports.
  gap : (x hi lo y : T) → le x hi → lt hi lo → le lo y → lt x y
  gap x hi lo y (inl p) q (inl r) = chain p (chain q r)
  gap x hi lo y (inl p) q (inr e) = subst (lt x) e (chain p q)
  gap x hi lo y (inr e) q (inl r) = subst (λ z → lt z y) (sym e) (chain q r)
  gap x hi lo y (inr e) q (inr h) = subst (lt x) h (subst (λ z → lt z lo) (sym e) q)

open Scale

-- A weakly monotone deterministic encoder can delete a strict sign,
-- but cannot create or reverse one.
Drops : Sign → Sign → Type₀
Drops seen actual = (seen ≡ tie) ⊎ (seen ≡ actual)

Sound : Result → Result → Type₀
Sound seen actual = (seen ≡ unknown) ⊎ (seen ≡ actual)

joint : {i j u v : Sign} → Drops i u → Drops j v → Sound (decode i j) (decode u v)
joint {j = j} (inl e) _ = inl (cong (λ z → decode z j) e)
joint {i = i} {j = j} (inr _) (inl e) = inl (exchange i j ∙ cong (λ z → decode z i) e)
joint (inr p) (inr q) = inr (cong₂ decode p q)

module Map (A B : Scale) (f : T A → T B) where
  Strict Monotone Exact Safe : Type₀
  Strict = ∀ x y → lt A x y → lt B (f x) (f y)
  Monotone = ∀ x y → lt A x y → le B (f x) (f y)
  Exact = ∀ x y → sign B (f x) (f y) ≡ sign A x y
  Safe = ∀ x y → Drops (sign B (f x) (f y)) (sign A x y)

  exact : Strict → Exact
  exact h x y with compare A x y
  ... | rises p = up-if B (f x) (f y) (h x y p)
  ... | falls q = down-if B (f x) (f y) (h y x q)
  ... | equal e = tie-if B (f x) (f y) (cong f e)

  safe : Monotone → Safe
  safe h x y with compare A x y
  ... | equal e = inl (tie-if B (f x) (f y) (cong f e))
  ... | rises p with h x y p
  ...   | inl q = inr (up-if B (f x) (f y) q)
  ...   | inr e = inl (tie-if B (f x) (f y) e)
  safe h x y | falls p with h y x p
  ...   | inl q = inr (down-if B (f x) (f y) q)
  ...   | inr e = inl (tie-if B (f x) (f y) (sym e))

-- The inputs are two reports PER EVENT, generated separately. The
-- decoder is never given an ordering of T A against T B.
readout : (A B : Scale) → T A → T B → T A → T B → Result
readout A B u v u′ v′ = decode (sign A u u′) (sign B v v′)

module Pair (A B C D : Scale) (f : T A → T C) (g : T B → T D) where
  invariant : Map.Strict A C f → Map.Strict B D g →
    ∀ u v u′ v′ → readout C D (f u) (g v) (f u′) (g v′) ≡ readout A B u v u′ v′
  invariant hf hg u v u′ v′ =
    cong₂ decode (Map.exact A C f hf u u′) (Map.exact B D g hg v v′)

  quantized : Map.Monotone A C f → Map.Monotone B D g →
    ∀ u v u′ v′ → Sound (readout C D (f u) (g v) (f u′) (g v′)) (readout A B u v u′ v′)
  quantized hf hg u v u′ v′ =
    joint (Map.safe A C f hf u u′) (Map.safe B D g hg v v′)

-- Assume the direct-light law for a flash between stationary endpoints
-- in flat 1+1, c = 1. Arrival arguments are (t + x) + (-L), (t - x) + R.
-- The shifts are arbitrary constants, with no need to expose them.
module Window (X : Scale) (_+_ : T X → T X → T X) (neg : T X → T X)
              (shift : (k : T X) → Map.Strict X X (λ a → a + k))
              (L R : T X) where
  record Flash : Type₀ where
    constructor flash
    field
      t x : T X
      inside-L : le X L x
      inside-R : le X x R
    u = t + x
    v = t + neg x
    at-L = u + neg L
    at-R = v + R
  open Flash

  causal : Flash → Flash → Result
  causal p q = readout X X (u p) (v p) (u q) (v q)

  module Clocks (A B : Scale) (f : T X → T A) (g : T X → T B)
                (hf : Map.Strict X A f) (hg : Map.Strict X B g) where
    left : Flash → T A
    left p = f (at-L p)
    right : Flash → T B
    right p = g (at-R p)

    without-synchrony : (p q : Flash) →
      readout A B (left p) (right p) (left q) (right q) ≡ causal p q
    without-synchrony p q =
      Pair.invariant X X A B f g hf hg (at-L p) (at-R p) (at-L q) (at-R q)
      ∙ Pair.invariant X X X X (λ a → a + neg L) (λ b → b + R)
          (shift (neg L)) (shift R) (u p) (v p) (u q) (v q)

    finite : (C D : Scale) (a : T A → T C) (b : T B → T D) →
      Map.Monotone A C a → Map.Monotone B D b →
      (p q : Flash) → Sound
        (readout C D (a (left p)) (b (right p)) (a (left q)) (b (right q)))
        (causal p q)
    finite C D a b ha hb p q with
      Pair.quantized A B C D a b ha hb (left p) (right p) (left q) (right q)
    ... | inl abstain = inl abstain
    ... | inr e = inr (e ∙ without-synchrony p q)

-- Explicit indistinguishable histories in a window with L = 0, R = 4.
module Controls where
  open import Cubical.Data.Int.Base using (ℤ; pos; _+_; -_)
  import Cubical.Data.Int.Order as O
  open import Cubical.Data.Unit.Base using (Unit; tt)

  Z : Scale
  T Z = ℤ
  lt Z = O._<_
  compare Z x y with x O.≟ y
  ... | O.lt p = rises p
  ... | O.gt q = falls q
  ... | O.eq e = equal e
  irrefl Z _ = O.isIrrefl<
  chain Z = O.isTrans<

  translation : (k : ℤ) → Map.Strict Z Z (λ a → a + k)
  translation k x y p = O.<-+o {o = k} p

  open Window Z _+_ -_ translation (pos 0) (pos 4)
  open Flash

  a b c d e : Flash
  a = flash (pos 2) (pos 1) (inl (0 , refl)) (inl (2 , refl))
  b = flash (pos 4) (pos 1) (inl (0 , refl)) (inl (2 , refl))
  c = flash (pos 2) (pos 3) (inl (2 , refl)) (inl (0 , refl))
  d = flash (pos 3) (pos 0) (inr refl) (inl (3 , refl))
  e = flash (pos 3) (pos 2) (inl (1 , refl)) (inl (1 , refl))

  ab : causal a b ≡ future
  ab = refl

  ac : causal a c ≡ spacelike
  ac = refl

  de : causal d e ≡ spacelike
  de = refl

  different : future ≡ spacelike → ⊥
  different h = subst P h tt
    where
    P : Result → Type₀
    P future = Unit
    P _ = ⊥

  -- Left alone sees (3,5) in both worlds. No total exact decoder.
  one-end-insufficient : (f : ℤ → ℤ → Result) →
    f (at-L a) (at-L b) ≡ causal a b →
    f (at-L a) (at-L c) ≡ causal a c → ⊥
  one-end-insufficient f p q = different (sym p ∙ q)

  -- Without flash matching, both detectors can supply the same sorted
  -- lists (3,5), (5,7) for a,b and d,e. The pairing changes the answer.
  unmatched : (f : ℤ → ℤ → ℤ → ℤ → Result) →
    f (at-L a) (at-L b) (at-R a) (at-R b) ≡ causal a b →
    f (at-L d) (at-L e) (at-R e) (at-R d) ≡ causal d e → ⊥
  unmatched f p q = different (sym p ∙ q)

  -- A right-clock reset of +4 for c makes both paired transcripts agree.
  -- Translation is strictly increasing. Two different translations for two
  -- flashes need not respect the order that one clock would have recorded.
  reset : (f : ℤ → ℤ → ℤ → ℤ → Result) →
    f (at-L a) (at-R a) (at-L b) (at-R b) ≡ causal a b →
    f (at-L a) (at-R a) (at-L c) (at-R c + pos 4) ≡ causal a c → ⊥
  reset f p q = different (sym p ∙ q)

  -- A fixed new zero on the left reverses a cross-clock comparison,
  -- even though all within-clock comparisons are unchanged.
  cross-before : sign Z (at-L a) (at-R a) ≡ up
  cross-before = refl

  cross-after : sign Z (at-L a + pos 4) (at-R a) ≡ down
  cross-after = refl

  erase : ℤ → ℤ
  erase _ = pos 0

  monotone-erasure : Map.Monotone Z Z erase
  monotone-erasure _ _ _ = inr refl

  no-coverage : ∀ p q →
    readout Z Z (at-L p) (erase (at-R p)) (at-L q) (erase (at-R q)) ≡ unknown
  no-coverage p q = exchange (sign Z (at-L p) (at-L q)) tie
