{-# OPTIONS --safe --without-K #-}
module SelectionDepth.OrbitPriceSymmetry where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Sigma using (Σ; _,_)

-- =========================================================================
-- Pilot B39 (Tick 8 — EVEN Tick Step-Back #4, Answering Codex A37 §5!):
--   Where Do Fair Prices Come From? Exact Orbit-Symmetry & Refinement Law!
--     Part A: Under Law-1 symmetry invariance (`p (act g x) ≡ p x`),
--             a TRANSITIVE symmetry group on a finite menu uniquely forces
--             EQUAL prices across all outcomes (`N * p x ≡ total`), and
--             additive refinement across a transitive (k + m)-ticket orbit
--             uniquely locks coarse price `(k + m) * p(E) ≡ k * total`!
--     Part B: SPLIT-SECTOR FREEDOM CONTROL — On a 4-ticket menu split into
--             two disconnected orbits `{a1,a2} ⊔ {b1,b2}` (no executable
--             symmetry bridging A and B), BOTH balanced `(1,1,1,1)` AND
--             stasis `(0,0,2,2)` (sector A price = 0!) are 100% symmetry-
--             invariant with the same total price 4!
-- Zero postulates, --safe --without-K --no-libraries.
-- =========================================================================

data Void : Set where

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

cong : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

-- Nat arithmetic helpers
+-zero-r : ∀ n → n + 0 ≡ n
+-zero-r zero    = refl
+-zero-r (suc n) = cong suc (+-zero-r n)

+-suc-r : ∀ a b → a + suc b ≡ suc (a + b)
+-suc-r zero    b = refl
+-suc-r (suc a) b = cong suc (+-suc-r a b)

+-comm : ∀ a b → a + b ≡ b + a
+-comm zero    b = sym (+-zero-r b)
+-comm (suc a) b = trans (cong suc (+-comm a b)) (sym (+-suc-r b a))

+-assoc : ∀ a b c → (a + b) + c ≡ a + (b + c)
+-assoc zero    b c = refl
+-assoc (suc a) b c = cong suc (+-assoc a b c)

*-zero-r : ∀ n → n * 0 ≡ 0
*-zero-r zero    = refl
*-zero-r (suc n) = *-zero-r n

*-suc-r : ∀ a b → a * suc b ≡ a + a * b
*-suc-r zero    b = refl
*-suc-r (suc a) b =
  cong suc
    (trans (cong (λ z → b + z) (*-suc-r a b))
      (trans (sym (+-assoc b a (a * b)))
        (trans (cong (λ z → z + a * b) (+-comm b a))
               (+-assoc a b (a * b)))))

*-comm : ∀ a b → a * b ≡ b * a
*-comm zero    b = sym (*-zero-r b)
*-comm (suc a) b = trans (cong (λ z → b + z) (*-comm a b)) (sym (*-suc-r b a))

*-distrib-r : ∀ a b k → (a + b) * k ≡ a * k + b * k
*-distrib-r zero    b k = refl
*-distrib-r (suc a) b k =
  trans (cong (λ z → k + z) (*-distrib-r a b k))
        (sym (+-assoc k (a * k) (b * k)))

*-assoc : ∀ a b c → (a * b) * c ≡ a * (b * c)
*-assoc zero    b c = refl
*-assoc (suc a) b c =
  trans (*-distrib-r b (a * b) c)
        (cong (λ z → b * c + z) (*-assoc a b c))

-- List helpers
length : ∀ {A : Set} → List A → Nat
length []       = 0
length (_ ∷ xs) = suc (length xs)

_++_ : ∀ {A : Set} → List A → List A → List A
[]       ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

sumPrices : ∀ {A : Set} → (A → Nat) → List A → Nat
sumPrices p []       = 0
sumPrices p (x ∷ xs) = p x + sumPrices p xs

sumPrices-++ : ∀ {A : Set} (p : A → Nat) (xs ys : List A)
  → sumPrices p (xs ++ ys) ≡ sumPrices p xs + sumPrices p ys
sumPrices-++ p []       ys = refl
sumPrices-++ p (x ∷ xs) ys =
  trans (cong (λ z → p x + z) (sumPrices-++ p xs ys))
        (sym (+-assoc (p x) (sumPrices p xs) (sumPrices p ys)))

length-++ : ∀ {A : Set} (xs ys : List A)
  → length (xs ++ ys) ≡ length xs + length ys
length-++ []       ys = refl
length-++ (_ ∷ xs) ys = cong suc (length-++ xs ys)

-- -------------------------------------------------------------------------
-- Part A: Transitive Symmetry Uniquely Fixes Prices & Refinement Ratios!
-- -------------------------------------------------------------------------

-- Theorem A1: If a symmetry action `act : G -> X -> X` preserves price `p`
-- and acts transitively on `X`, then `p` is constant across all of `X`.
transitive-forces-constant :
  ∀ {G X : Set}
    (act   : G → X → X)
    (p     : X → Nat)
    (invar : ∀ g x → p (act g x) ≡ p x)
    (transG : ∀ x y → Σ G (λ g → act g x ≡ y))
    (x y   : X)
  → p x ≡ p y
transitive-forces-constant act p invar transG x y with transG x y
... | g , eq = trans (sym (invar g x)) (cong p eq)

-- Lemma A2: Summing a constant price `c` over a list `xs` gives `length xs * c`.
sum-constant :
  ∀ {X : Set} (p : X → Nat) (c : Nat) (xs : List X)
  → (∀ x → p x ≡ c)
  → sumPrices p xs ≡ length xs * c
sum-constant p c []       _   = refl
sum-constant p c (x ∷ xs) all =
  trans (cong (λ z → z + sumPrices p xs) (all x))
        (cong (λ z → c + z) (sum-constant p c xs all))

-- Theorem A3 (Transitive Orbit Price Lock):
-- On ANY menu `xs` whose elements lie in ONE transitive Law-1 symmetry orbit,
-- every element `x0` satisfies `length xs * p x0 ≡ sumPrices p xs`
-- (i.e. exact fair price `p x0 = total / N`!).
transitive-orbit-price-lock :
  ∀ {G X : Set}
    (act    : G → X → X)
    (p      : X → Nat)
    (invar  : ∀ g x → p (act g x) ≡ p x)
    (transG : ∀ x y → Σ G (λ g → act g x ≡ y))
    (xs     : List X)
    (x0     : X)
  → length xs * p x0 ≡ sumPrices p xs
transitive-orbit-price-lock act p invar transG xs x0 =
  sym (sum-constant p (p x0) xs (λ y → transitive-forces-constant act p invar transG y x0))

-- Theorem A4 (Additive Refinement Price Ratio Lock):
-- Suppose coarse event E refines to micro-tickets `es` (size k) and its
-- complement refines to `cs` (size m), so full menu is `es ++ cs` (size k+m).
-- If ONE transitive Law-1 symmetry group acts on all micro-tickets, then
-- the coarse price `pE = sumPrices p es` satisfies the EXACT rational ratio:
--   length (es ++ cs) * pE ≡ length es * sumPrices p (es ++ cs)
-- i.e.  p(E) / total = k / (k + m)  with ZERO assumed probability measure!
refinement-ratio-lock :
  ∀ {G X : Set}
    (act    : G → X → X)
    (p      : X → Nat)
    (invar  : ∀ g x → p (act g x) ≡ p x)
    (transG : ∀ x y → Σ G (λ g → act g x ≡ y))
    (es cs  : List X)
    (x0     : X)
  → length (es ++ cs) * sumPrices p es
    ≡ length es * sumPrices p (es ++ cs)
refinement-ratio-lock act p invar transG es cs x0 =
  trans
    (cong (λ z → length (es ++ cs) * z)
          (sym (transitive-orbit-price-lock act p invar transG es x0)))
    (trans
      (sym (*-assoc (length (es ++ cs)) (length es) (p x0)))
      (trans
        (cong (λ z → z * p x0) (*-comm (length (es ++ cs)) (length es)))
        (trans
          (*-assoc (length es) (length (es ++ cs)) (p x0))
          (cong (λ z → length es * z)
                (transitive-orbit-price-lock act p invar transG (es ++ cs) x0)))))

-- -------------------------------------------------------------------------
-- Part B: Split-Sector Freedom Control (Two Disconnected Orbits!)
-- Menu `SplitMenu` has two disjoint sectors:
--   Sector A (e.g. "active/serve"): {a1, a2}
--   Sector B (e.g. "idle/stasis"):  {b1, b2}
-- Symmetry group `SplitSym` allows flipping within A, within B, or both,
-- but NO symmetry maps Sector A into Sector B!
-- Result: BOTH `pBalanced` (sector A price = 2/4 = 1/2) AND `pStasis`
-- (sector A price = 0/4 = 0!) are 100% symmetry-invariant with total = 4!
-- -------------------------------------------------------------------------

data SplitMenu : Set where
  a1 a2 b1 b2 : SplitMenu

allSplit : List SplitMenu
allSplit = a1 ∷ a2 ∷ b1 ∷ b2 ∷ []

sectorA : List SplitMenu
sectorA = a1 ∷ a2 ∷ []

data SplitSym : Set where
  sId sFlipA sFlipB sFlipBoth : SplitSym

actSplit : SplitSym → SplitMenu → SplitMenu
actSplit sId       x  = x
actSplit sFlipA    a1 = a2
actSplit sFlipA    a2 = a1
actSplit sFlipA    b1 = b1
actSplit sFlipA    b2 = b2
actSplit sFlipB    a1 = a1
actSplit sFlipB    a2 = a2
actSplit sFlipB    b1 = b2
actSplit sFlipB    b2 = b1
actSplit sFlipBoth a1 = a2
actSplit sFlipBoth a2 = a1
actSplit sFlipBoth b1 = b2
actSplit sFlipBoth b2 = b1

pBalanced : SplitMenu → Nat
pBalanced a1 = 1
pBalanced a2 = 1
pBalanced b1 = 1
pBalanced b2 = 1

pStasis : SplitMenu → Nat
pStasis a1 = 0
pStasis a2 = 0
pStasis b1 = 2
pStasis b2 = 2

balanced-invar : ∀ g x → pBalanced (actSplit g x) ≡ pBalanced x
balanced-invar sId       a1 = refl
balanced-invar sId       a2 = refl
balanced-invar sId       b1 = refl
balanced-invar sId       b2 = refl
balanced-invar sFlipA    a1 = refl
balanced-invar sFlipA    a2 = refl
balanced-invar sFlipA    b1 = refl
balanced-invar sFlipA    b2 = refl
balanced-invar sFlipB    a1 = refl
balanced-invar sFlipB    a2 = refl
balanced-invar sFlipB    b1 = refl
balanced-invar sFlipB    b2 = refl
balanced-invar sFlipBoth a1 = refl
balanced-invar sFlipBoth a2 = refl
balanced-invar sFlipBoth b1 = refl
balanced-invar sFlipBoth b2 = refl

stasis-invar : ∀ g x → pStasis (actSplit g x) ≡ pStasis x
stasis-invar sId       a1 = refl
stasis-invar sId       a2 = refl
stasis-invar sId       b1 = refl
stasis-invar sId       b2 = refl
stasis-invar sFlipA    a1 = refl
stasis-invar sFlipA    a2 = refl
stasis-invar sFlipA    b1 = refl
stasis-invar sFlipA    b2 = refl
stasis-invar sFlipB    a1 = refl
stasis-invar sFlipB    a2 = refl
stasis-invar sFlipB    b1 = refl
stasis-invar sFlipB    b2 = refl
stasis-invar sFlipBoth a1 = refl
stasis-invar sFlipBoth a2 = refl
stasis-invar sFlipBoth b1 = refl
stasis-invar sFlipBoth b2 = refl

same-total-price : sumPrices pBalanced allSplit ≡ sumPrices pStasis allSplit
same-total-price = refl

sectorA-prices-differ : sumPrices pBalanced sectorA ≡ sumPrices pStasis sectorA → Void
sectorA-prices-differ ()
