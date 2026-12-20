{-# OPTIONS --safe --without-K #-}
module StreamA.CovertService where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.Equality using (_≡_; refl)

infix 4 _≤_
data _≤_ : Nat → Nat → Set where
  z : ∀ {a} → 0 ≤ a
  s : ∀ {m n} → m ≤ n → suc m ≤ suc n

same : ∀ a → a ≤ a
same zero = z
same (suc a) = s (same a)

inc : ∀ {a b} → a ≤ b → a ≤ suc b
inc z = z
inc (s p) = s (inc p)

pad : ∀ a b → b ≤ a + b
pad zero b = same b
pad (suc a) b = inc (pad a b)

plus : ∀ {a b c d} → a ≤ b → c ≤ d → a + c ≤ b + d
plus {b = zero} z q = q
plus {b = suc b} z q = inc (plus {b = b} z q)
plus (s p) q = s (plus p q)

chain : ∀ {a b c} → a ≤ b → b ≤ c → a ≤ c
chain z _ = z
chain (s p) (s q) = s (chain p q)

times : ∀ a {b c} → b ≤ c → a * b ≤ a * c
times zero h = z
times (suc a) h = plus h (times a h)

assoc : ∀ a b c → (a + b) + c ≡ a + (b + c)
assoc zero b c = refl
assoc (suc a) b c rewrite assoc a b c = refl

-- Four conditional weights (++,+-,-+,--). The magnitude of the
-- mean response of the two calls is |pp-mm| in common units.
gap : Nat → Nat → Nat
gap zero n = n
gap (suc m) zero = suc m
gap (suc m) (suc n) = gap m n

agree : ∀ p m → gap p m ≤ p + m
agree zero m = same m
agree (suc p) zero = s (right p)
  where
  right : ∀ i → i ≤ i + 0
  right zero = z
  right (suc i) = s (right i)
agree (suc p) (suc m) = inc (chain (agree p m) (plus (same p) (inc (same m))))

paired : ∀ pp pm mp mm →
         gap pp mm + (pm + mp) ≤ (pp + mm) + (pm + mp)
paired pp pm mp mm = plus (agree pp mm) (same (pm + mp))

-- Common audit disagreement x is charged against game deficit d.
-- Tail disagreement y is bounded by variation v. e is an anchor error.
disagreement : ∀ x y d e v → x ≤ d + e → y ≤ v →
               x + y ≤ d + (e + v)
disagreement x y d e v p q = step
  where
  transport : ∀ {a b c : Nat} → a ≤ b → b ≡ c → a ≤ c
  transport h refl = h
  step = transport (plus p q) (assoc d e v)

-- If common service mass is c and mode-exclusive bursts have masses
-- a and g, full service of the audit needs c+a. Game cover costs h(c+g).
cover : ∀ c a g v h → a ≤ v →
        h * (c + a) ≤ h * ((c + g) + v)
cover c a g v h p rewrite assoc c g v =
  times h (plus (same c) (chain p (pad g v)))

data Served (k : Nat) : Nat → Nat → Set where
  idle : Served k 0 0
  slot : ∀ {t n b} → b ≤ k → Served k t n → Served k (suc t) (b + n)

capacity : ∀ {k t n} → Served k t n → n ≤ t * k
capacity idle = z
capacity (slot p q) = plus p (capacity q)

data Empty : Set where

too-many : ∀ n → suc n ≤ n → Empty
too-many zero ()
too-many (suc n) (s p) = too-many n p

no-six : Served 6 10 64 → Empty
no-six record64 = too-many 60 (chain (inc (inc (inc (same 61)))) (capacity record64))

five : 10 * 5 + 14 ≡ 64
five = refl

six : 10 * 6 + 4 ≡ 64
six = refl

-- Round 1124 * (p_C + (1/10 + 1/6) sqrt(2)/264) upward
-- to 961, and 1124 sqrt(2)/264 downward to 6.
intercept : 2 * (139657 * 139657) + 69727 ≡ 197505 * 197505
intercept = refl

slope : 1584 * 1584 + 17696 ≡ 2 * (1124 * 1124)
slope = refl
