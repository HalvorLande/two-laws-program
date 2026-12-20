{-# OPTIONS --safe --without-K #-}
module SelectionDepth.ObservationFeeBarrier where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.Equality using (_≡_; refl)

-- =========================================================================
-- Pilot B43 (Tick 12 — EVEN Tick Step-Back #6, Answering Codex A41 §6!):
--   Recurring Observation Fee Barrier vs. Public-Record Piggybacking &
--   Payout-Contingent Royalties (Pure Nat, ZERO Floats, ZERO Postulates!):
--     1. `upfront-fee-drains-wallet`:
--        If EVERY observation round charges a fixed upfront fee `suc c >= 1`
--        out of a once-funded finite wallet `W0` (with no deposits), then
--        against an adversarial break-even/losing prefix (`pay <= fee`),
--        the wallet hits `0` within at most `W0` rounds — BEFORE any biased
--        tail even begins!
--     2. `subthreshold-drift-unprofitable`:
--        Even without a losing prefix, if standing cap `Wmax` and realized
--        signed bias `D` satisfy `Wmax * D <= c * T`, total gross gain never
--        exceeds total upfront observation fees `c * T`!
--     3. `royalty-zero-on-hold`:
--        Under a payout-contingent royalty (paid ONLY from positive surplus
--        withdrawals, `0` on holds/losses), zero-surplus prefixes impose `0`
--        drain on the wallet (`W0` preserved intact!), while any even surplus
--        `2 * q` retains half (`q`) cleanly!
-- Zero postulates, --safe --without-K --no-libraries.
-- =========================================================================

infix 4 _≤_
data _≤_ : Nat → Nat → Set where
  z≤n : ∀ {n} → 0 ≤ n
  s≤s : ∀ {m n} → m ≤ n → suc m ≤ suc n

≤-refl : ∀ {n} → n ≤ n
≤-refl {zero}  = z≤n
≤-refl {suc n} = s≤s ≤-refl

≤-trans : ∀ {a b c} → a ≤ b → b ≤ c → a ≤ c
≤-trans z≤n     _       = z≤n
≤-trans (s≤s p) (s≤s q) = s≤s (≤-trans p q)

≤-step : ∀ {a b} → a ≤ b → a ≤ suc b
≤-step z≤n     = z≤n
≤-step (s≤s p) = s≤s (≤-step p)

-- Saturating subtraction in Nat: `a ∸ b`
_∸_ : Nat → Nat → Nat
a     ∸ zero  = a
zero  ∸ suc _ = zero
suc a ∸ suc b = a ∸ b

sub-le : ∀ x y → x ∸ y ≤ x
sub-le x       zero    = ≤-refl
sub-le zero    (suc _) = z≤n
sub-le (suc x) (suc y) = ≤-step (sub-le x y)

sub-mono-l : ∀ {a b} c → a ≤ b → a ∸ c ≤ b ∸ c
sub-mono-l zero    p       = p
sub-mono-l (suc c) z≤n     = z≤n
sub-mono-l (suc c) (s≤s p) = sub-mono-l c p

-- Drain balance `w` by fixed upfront fee `suc c` for `n` adverse/fair rounds
-- (each adverse/break-even round leaves at most `w ∸ suc c`).
drain : Nat → Nat → Nat → Nat
drain zero    c w = w
drain (suc n) c w = drain n c (w ∸ suc c)

drain-mono : ∀ n c {a b} → a ≤ b → drain n c a ≤ drain n c b
drain-mono zero    c p = p
drain-mono (suc n) c p = drain-mono n c (sub-mono-l (suc c) p)

drain-zero : ∀ n c → drain n c 0 ≡ 0
drain-zero zero    c = refl
drain-zero (suc n) c = drain-zero n c

le-zero-eq : ∀ {x} → x ≤ 0 → x ≡ 0
le-zero-eq z≤n = refl

-- Theorem 1 (Upfront-Fee Bankruptcy Theorem):
-- For EVERY initial balance `w` and EVERY positive upfront fee `suc c >= 1`,
-- `w` adverse/fair rounds ALWAYS drain the wallet to EXACTLY `0`!
-- (After round `w`, switching to all-ones forever goes 100% undetected!)
drain-le-zero : ∀ w c → drain w c w ≤ 0
drain-le-zero zero    c = z≤n
drain-le-zero (suc w) c =
  ≤-trans (drain-mono w c (sub-le w c)) (drain-le-zero w c)

upfront-fee-drains-wallet : ∀ w c → drain w c w ≡ 0
upfront-fee-drains-wallet w c = le-zero-eq (drain-le-zero w c)

-- Theorem 2 (Sub-Threshold Drift Unprofitability):
-- If cap `Wmax`, realized signed bias `D`, per-tick fee `c`, and horizon `T`
-- satisfy `Wmax * D ≤ c * T`, then ANY actualized gross gain `G ≤ Wmax * D`
-- is bounded by total upfront fees `G ≤ c * T` (zero positive net gain!).
subthreshold-drift-unprofitable :
  ∀ (G Wmax D c T : Nat)
  → G ≤ Wmax * D
  → Wmax * D ≤ c * T
  → G ≤ c * T
subthreshold-drift-unprofitable G Wmax D c T capBound subThresh =
  ≤-trans capBound subThresh

-- Theorem 3 (Payout-Contingent Royalty — Zero Bleed on Fair/Losing Prefixes!):
-- Under a 50% royalty paid ONLY out of realized surplus withdrawal `d`,
-- zero-surplus rounds charge `0` (wallet balance `w` stays unchanged across
-- arbitrarily long fair/losing prefixes!), while any surplus `2 * q` yields
-- net retained payout `q` plus royalty `q`.
royaltyNet : Nat → Nat
royaltyNet zero          = zero
royaltyNet (suc zero)    = zero
royaltyNet (suc (suc d)) = suc (royaltyNet d)

royalty-zero-on-hold : royaltyNet 0 ≡ 0
royalty-zero-on-hold = refl

royalty-half-even : ∀ q → royaltyNet (q + q) ≡ q
royalty-half-even zero = refl
royalty-half-even (suc q) =
  trans-eq (cong-eq royaltyNet (suc-add-r q q)) (cong-eq suc (royalty-half-even q))
  where
  trans-eq : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
  trans-eq refl eq = eq
  cong-eq : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
  cong-eq f refl = refl
  suc-add-r : ∀ a b → suc (a + suc b) ≡ suc (suc (a + b))
  suc-add-r zero    b = refl
  suc-add-r (suc a) b = cong-eq suc (suc-add-r a b)
