{-# OPTIONS --safe --without-K #-}

-- Sprint 2, turn 21. Old holes without a rule about snapshots, and how accounts
-- of one whole fit together.
--
--   fits-by-itself     accounts of one whole fit together, IF each of them is true to
--                      the whole on what all can read. That premise (`same`) is the
--                      clause "must fit together" itself, so the clause is needed
--                      (corrected in turn 23 after Gemini's audit)
--   ways-follow-price  if every small exchange changes the number of ways by the price
--                      of the area, then so does every chain of exchanges
--   old-hole           if the whole is settled, what has come out of a hole can never be
--                      more open than the hole has ways left, plus what lies between
module Opus.S2_OldHoles where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Opus.S2_AreaLaw using (sym; trans; cong; cong₂)
open import Opus.S2_MustAnswer using (⊥; pred; _≤_; +assoc; +comm)

-- ------------------------------------------------------------- one whole fits

module _ {Whole View Common : Set} {Account : View → Set}
  (account : ∀ v → Whole → Account v)          -- how the whole appears from v
  (shared : ∀ v → Account v → Common)          -- the part that all of them can read
  (same : ∀ v w s → shared v (account v s) ≡ shared w (account w s)) where

  FromWhole : (∀ v → Account v) → Set
  FromWhole a = Σ Whole λ s → ∀ v → a v ≡ account v s

  fits-by-itself : ∀ a → FromWhole a → ∀ v w → shared v (a v) ≡ shared w (a w)
  fits-by-itself a (s , from) v w =
    trans (cong (shared v) (from v)) (trans (same v w s) (sym (cong (shared w) (from w))))

-- ------------------------------------------------------------ ways and price

data Chain {Hole : Set} (Step : Hole → Hole → Set) : Hole → Hole → Set where
  stay : ∀ {h} → Chain Step h h
  then : ∀ {a b c} → Step a b → Chain Step b c → Chain Step a c

module _ {Hole : Set} (Step : Hole → Hole → Set) (ways price : Hole → Nat)
  -- log(ways) and price change by the same amount in one step: a - b = a' - b'
  (step : ∀ {a b} → Step a b → ways a + price b ≡ ways b + price a) where

  private
    cancel : ∀ a {b c} → a + b ≡ a + c → b ≡ c
    cancel zero e = e
    cancel (suc a) e = cancel a (cong pred e)

    swap : ∀ a b c → a + (b + c) ≡ b + (a + c)
    swap a b c = trans (sym (+assoc a b c)) (trans (cong (_+ c) (+comm a b)) (+assoc b a c))

    join : ∀ wa wb wc pa pb pc → wa + pb ≡ wb + pa → wb + pc ≡ wc + pb → wa + pc ≡ wc + pa
    join wa wb wc pa pb pc e f = cancel (wb + pb)
      (trans (mix wb pb wa pc) (trans (cong₂ _+_ f e)
        (trans (mix′ wc pb wb pa) refl)))
      where
      -- (wb + pb) + (wa + pc) = (wb + pc) + (wa + pb)
      mix : ∀ a b c d → (a + b) + (c + d) ≡ (a + d) + (c + b)
      mix a b c d = trans (+assoc a b (c + d)) (trans (cong (a +_)
        (trans (+comm b (c + d)) (trans (cong (_+ b) (+comm c d)) (+assoc d c b)))) (sym (+assoc a d (c + b))))
      -- (wc + pb) + (wb + pa) = (wb + pb) + (wc + pa)
      mix′ : ∀ a b c d → (a + b) + (c + d) ≡ (c + b) + (a + d)
      mix′ a b c d = trans (+assoc a b (c + d)) (trans (cong (a +_) (swap b c d))
        (trans (swap a c (b + d)) (trans (cong (c +_) (swap a b d)) (sym (+assoc c b (a + d))))))

  ways-follow-price : ∀ {a b} → Chain Step a b → ways a + price b ≡ ways b + price a
  ways-follow-price stay = refl
  ways-follow-price (then {a} {b} {c} s rest) =
    join (ways a) (ways b) (ways c) (price a) (price b) (price c) (step s) (ways-follow-price rest)

-- ------------------------------------------------------------------ old holes

≤-trans : ∀ {a b c} → a ≤ b → b ≤ c → a ≤ c
≤-trans {a} (k , p) (l , q) = k + l , trans (sym (+assoc a k l)) (trans (cong (_+ l) p) q)

more : ∀ {a b} c → a ≤ b → (a + c) ≤ (b + c)
more {a} c (k , p) = k , trans (+assoc a c k) (trans (cong (a +_) (+comm c k)) (trans (sym (+assoc a k c)) (cong (_+ c) p)))

record Evaporation : Set where
  field
    out rest hole between ways : Nat           -- entropies, and log(number of ways)
    settled : out ≡ rest                       -- the whole is settled
    parts : rest ≤ (hole + between)            -- the rest is the hole and what lies between
    finite : hole ≤ ways                       -- no more open than there are ways

old-hole : (E : Evaporation) → Evaporation.out E ≤ (Evaporation.ways E + Evaporation.between E)
old-hole E = subst-left (sym settled) (≤-trans parts (more between finite))
  where
  open Evaporation E
  subst-left : ∀ {a b c} → b ≡ a → b ≤ c → a ≤ c
  subst-left refl x = x
