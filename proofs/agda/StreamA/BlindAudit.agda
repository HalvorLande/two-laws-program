{-# OPTIONS --safe --without-K #-}
module StreamA.BlindAudit where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.Equality using (_≡_; refl)

infix 4 _≤_
data _≤_ : Nat → Nat → Set where
  z : ∀ {n} → 0 ≤ n
  s : ∀ {a b} → a ≤ b → suc a ≤ suc b

same : ∀ a → a ≤ a
same zero = z
same (suc n) = s (same n)

inc : ∀ {a b} → a ≤ b → a ≤ suc b
inc z = z
inc (s p) = s (inc p)

plus : ∀ {a b c d} → a ≤ b → c ≤ d → a + c ≤ b + d
plus {b = zero} z p = p
plus {b = suc b} z p = inc (plus {b = b} z p)
plus (s p) q = s (plus p q)

times : ∀ n {a b} → a ≤ b → n * a ≤ n * b
times zero p = z
times (suc n) p = plus p (times n p)

chain : ∀ {a b c} → a ≤ b → b ≤ c → a ≤ c
chain z _ = z
chain (s p) (s q) = s (chain p q)

cancel : ∀ n {a b} → n + a ≤ n + b → a ≤ b
cancel zero p = p
cancel (suc n) (s p) = cancel n p

assoc : ∀ a b c → (a + b) + c ≡ a + (b + c)
assoc zero b c = refl
assoc (suc a) b c rewrite assoc a b c = refl

-- u = price * win mass, w = net game gain, f = game loss.
-- m = allowed extra game gain from transmission after leakage allowance.
-- p,n = audit charges for the positive and negative observations.
-- Hypotheses are the game inequality and the paired reference inequality.
joint : ∀ u w f m p n b →
        u + w ≤ u + (f + m) → m + n ≤ p →
        b * (w + n) ≤ b * (f + p)
joint u w f m p n b game audit = times b (chain step (plus (same f) audit))
  where
  sym : ∀ {a b : Nat} → a ≡ b → b ≡ a
  sym refl = refl
  step : w + n ≤ f + (m + n)
  step rewrite sym (assoc f m n) = plus (cancel u game) (same n)

-- Split both mode laws into common mass c and two disjoint tails of
-- mass tv. The matched observable lies in [-1,1]. Its common part
-- contributes the same amount on both sides. With zero audit mean
-- and maximal game mean, the common mass cannot exceed the tail.
signed-cost : ∀ c tv a → c ≤ a → a ≤ tv → c + tv ≤ tv + tv
signed-cost c tv a lower upper = plus (chain lower upper) (same tv)

-- Coupled probability mass c with discrepancy tv. The common part
-- contributes x to both expectations. A [0,1]-valued witness charges
-- at most tv on the game tail, at least zero on the audit tail.
transfer : ∀ x g a tv → g ≤ tv → x + g ≤ (x + a) + tv
transfer x g a tv h rewrite assoc x a tv = plus (same x) (chain h (pad a tv))
  where
  pad : ∀ i n → n ≤ i + n
  pad zero n = same n
  pad (suc i) n = inc (pad i n)

-- Any sequential comparison service, one packet per lane per slot.
data Served (k : Nat) : Nat → Nat → Set where
  first : Served k 0 0
  next : ∀ {t n b} → b ≤ k → Served k t n → Served k (suc t) (b + n)

deadline : ∀ {k t n} → Served k t n → n ≤ t * k
deadline first = z
deadline (next p r) = plus p (deadline r)

-- Finite stopping under four observed branches. All monetary quantities
-- include their branch probability masses in common integer units.
data Test : Nat → Nat → Set where
  stop : ∀ {a r} → r ≤ a → Test a r
  round4 : ∀ {a w f p n rw rf rp rn} →
           (w + f) + (p + n) ≤ a →
           Test w rw → Test f rf → Test p rp → Test n rn →
           Test a ((rw + rf) + (rp + rn))

bound : ∀ {a r} → Test a r → r ≤ a
bound (stop h) = h
bound (round4 h w f p n) =
  chain (plus (plus (bound w) (bound f)) (plus (bound p) (bound n))) h

-- Witness to the sign cancellation. An equal mixture of responses +1
-- and -1 has the same positive count as two zero-response probes, but
-- different total absolute response. Counts use a denominator of two.
data Response : Set where
  neg flat pos : Response

hits norm : Response → Nat
hits neg = 0
hits flat = 1
hits pos = 2
norm neg = 1
norm flat = 0
norm pos = 1

same-law : hits pos + hits neg ≡ hits flat + hits flat
same-law = refl

data Empty : Set where

no-single-calibration :
  (f : Nat → Nat) →
  (∀ a b → f (hits a + hits b) ≡ norm a + norm b) → Empty
no-single-calibration f spec = clash (f 2) (spec pos neg) (spec flat flat)
  where
  clash : ∀ n → n ≡ 2 → n ≡ 0 → Empty
  clash .2 refl ()

-- The two identical conditional probes have four product outcomes.
paired : Response → Nat
paired r = hits r * hits r + misses r * misses r
  where
  misses : Response → Nat
  misses neg = 2
  misses flat = 1
  misses pos = 0

paired-law : ∀ r → paired r ≡ 2 + 2 * (norm r * norm r)
paired-law neg = refl
paired-law flat = refl
paired-law pos = refl

-- The paired price is 872/1024 with TV up to 1/10.
price : 871 * 10 + 9 + 1 ≡ 872 * 10
price = refl

reserve : 152 + 872 ≡ 1024
reserve = refl
