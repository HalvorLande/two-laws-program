{-# OPTIONS --safe --without-K #-}

-- Where the blur of a cut may sit in an expanding world (message 047).
--
--   1. Stretch. If a blur made at the source doubles again and again on
--      its way, and still stays below one fixed bound for every arrival
--      time, it was zero. So "at most eps for every receiver" leaves no
--      blur at any source.
--   2. Two ends. If signals themselves obey an exact rule and only the
--      regions are blurred, a message through any number of relays is
--      blurred at its two ends only.
--
-- What this does not say: that quantum fields obey the exact rule. For
-- that see the script t047 and the theorem quoted there.
module Opus.Blur where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import LawV2.SelfContainmentGenerativity
  using (⊥-elim; ¬_; _≤_; z≤n; s≤s)

------------------------------------------------------------------------
-- 1. Stretch

double : Nat → Nat
double zero    = suc zero
double (suc n) = double n + double n

private
  ≤-refl : ∀ n → n ≤ n
  ≤-refl zero    = z≤n
  ≤-refl (suc n) = s≤s (≤-refl n)

  ≤-trans : ∀ {a b c} → a ≤ b → b ≤ c → a ≤ c
  ≤-trans z≤n       _         = z≤n
  ≤-trans (s≤s a≤b) (s≤s b≤c) = s≤s (≤-trans a≤b b≤c)

  left : ∀ a b → a ≤ a + b
  left zero    b = z≤n
  left (suc a) b = s≤s (left a b)

  plus : ∀ {a b c d} → a ≤ b → c ≤ d → a + c ≤ b + d
  plus {b = b} {d = d} z≤n c≤d = ≤-trans c≤d (right b d)
    where
    right : ∀ b d → d ≤ b + d
    right zero    d = ≤-refl d
    right (suc b) d = ≤-trans (right b d) (step (b + d))
      where
      step : ∀ n → n ≤ suc n
      step zero    = z≤n
      step (suc n) = s≤s (step n)
  plus (s≤s a≤b) c≤d = s≤s (plus a≤b c≤d)

  too-big : ∀ n → ¬ (suc n ≤ n)
  too-big (suc n) (s≤s le) = too-big n le

  some : ∀ n → suc zero ≤ double n
  some zero    = s≤s z≤n
  some (suc n) = ≤-trans (some n) (left (double n) (double n))

  outgrows : ∀ n → suc n ≤ double n
  outgrows zero    = s≤s z≤n
  outgrows (suc n) = plus (some n) (outgrows n)

no-source-blur : ∀ blur bound → (∀ n → blur * double n ≤ bound) → blur ≡ zero
no-source-blur zero    bound small = refl
no-source-blur (suc b) bound small =
  ⊥-elim (too-big bound (≤-trans (outgrows bound)
    (≤-trans (left (double bound) (b * double bound)) (small bound))))

------------------------------------------------------------------------
-- 2. Two ends

module _ {Place Region : Set}
  (_⟶_ : Place → Place → Set)                 -- the exact rule for signals
  (via : ∀ {a b c} → a ⟶ b → b ⟶ c → a ⟶ c)
  (Near : Region → Place → Set)               -- places a blurred region touches
  where

  data Relays : Place → Place → Set where
    direct : ∀ {a b} → a ⟶ b → Relays a b
    then   : ∀ {a b c} → a ⟶ b → Relays b c → Relays a c

  straight : ∀ {a b} → Relays a b → a ⟶ b
  straight (direct s)  = s
  straight (then s r) = via s (straight r)

  record Message (from to : Region) : Set where
    field
      {start end} : Place
      out    : Near from start
      travel : start ⟶ end
      in′    : Near to end

  relays-add-no-blur : ∀ {from to a b} →
    Near from a → Relays a b → Near to b → Message from to
  relays-add-no-blur o r i = record { out = o ; travel = straight r ; in′ = i }
