{-# OPTIONS --safe --without-K #-}

-- Sprint 3, turn 1. What a viewpoint sees and what its edge hides are its whole room.
--
--   law-then-even    if "what matter costs, the edge pays" holds for two things seen,
--                    they leave equally many hidden alternatives
--   even-then-law    and the other way round. So the price law needs only that what is
--                    hidden does not depend on what is seen
--   nothing-hidden   the whole is settled, and what does not touch shares nothing. Then
--                    a hidden part that is fully open has a single alternative
--   nobody-can-tell  every question is asked within reach or beyond the edge. If neither
--                    side can tell two alternatives apart, they are one (first half of Law 1)
--   frozen           if "what comes next" were the same for all pairs of alternatives, and
--                    one alternative stays as it is, then nothing ever happens
module Opus.S3_WholeRoom where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Opus.S2_AreaLaw using (Amounts; module Calc; sym; trans; cong; cong₂)
open import Opus.S2_MustAnswer using (⊥; amounts)

-- Counting. Of all D alternatives, those with m seen are edge(m) x hidden(m), and the odds
-- of m are this number over D. In logarithms: edge + hidden + cost = full.
module Account (Am : Amounts) {Seen : Set} where
  open Amounts Am using (M; cancel) renaming (_+_ to _⊹_)
  private module C = Calc Am

  module _ (edge hidden cost : Seen → M) (full : M)
    (count : ∀ m → (edge m ⊹ cost m) ⊹ hidden m ≡ full) where

    even-then-law : ∀ m n → hidden m ≡ hidden n → edge m ⊹ cost m ≡ edge n ⊹ cost n
    even-then-law m n e = cancel _ _ (hidden m)
      (trans (count m) (trans (sym (count n)) (cong ((edge n ⊹ cost n) ⊹_) (sym e))))

    law-then-even : ∀ m n → edge m ⊹ cost m ≡ edge n ⊹ cost n → hidden m ≡ hidden n
    law-then-even m n e = cancel _ _ (edge m ⊹ cost m)
      (trans (swap (hidden m) (edge m ⊹ cost m)) (trans (count m) (trans (sym (count n))
        (trans (cong (_⊹ hidden n) (sym e)) (sym (swap (hidden n) (edge m ⊹ cost m)))))))
      where
      swap : ∀ a b → a ⊹ b ≡ b ⊹ a
      swap a b = C.same (C.env (a ∷ b ∷ [])) (C.v 0 C.⊕ C.v 1) (C.v 1 C.⊕ C.v 0) refl

-- Entropies, as whole numbers of a small unit. X is hidden, K is seen + edge, O is the rest.
module _ (X K XK KO whole left : Nat)
  (settled : whole ≡ 0) (mirror : KO ≡ X)      -- the whole is settled, so both sides of a cut agree
  (contact : XK + KO ≡ whole + K)              -- X does not touch O: given K they share nothing
  (open-all : XK ≡ left + K)                   -- all alternatives are alike: X adds the log of its number
  where

  private
    open Calc amounts
    zero-sum : ∀ a b → a + b ≡ 0 → a ≡ 0
    zero-sum zero b _ = refl
    zero-sum (suc a) b ()
    drop : ∀ k a → a + k ≡ k → a ≡ 0
    drop k a e = Amounts.cancel amounts a 0 k e
    all : (left + X) + K ≡ K
    all = trans (same (env (left ∷ X ∷ K ∷ [])) ((v 0 ⊕ v 1) ⊕ v 2) ((v 0 ⊕ v 2) ⊕ v 1) refl)
            (trans (cong₂ _+_ (sym open-all) (sym mirror)) (trans contact (cong (_+ K) settled)))

  nothing-hidden : left ≡ 0
  nothing-hidden = zero-sum left X (drop K (left + X) all)

data Side (Within Beyond : Set) : Set where
  within : Within → Side Within Beyond
  beyond : Beyond → Side Within Beyond

nobody-can-tell : {Within Beyond Alt Answer : Set} (ask : Side Within Beyond → Alt → Answer) →
  (∀ x y → (∀ q → ask q x ≡ ask q y) → x ≡ y) →      -- Law 1: what no viewpoint can tell apart is the same
  ∀ x y → (∀ q → ask (within q) x ≡ ask (within q) y) →    -- it is not seen
  (∀ q → ask (beyond q) x ≡ ask (beyond q) y) → x ≡ y      -- it shares nothing across the edge
nobody-can-tell ask law x y unseen unshared = law x y λ { (within q) → unseen q ; (beyond q) → unshared q }

frozen : {Alt : Set} (next : Alt → Alt → Nat) →
  (∀ x y x' y' → (x ≡ y → ⊥) → (x' ≡ y' → ⊥) → next x y ≡ next x' y') →
  (Σ Alt λ s → Σ Alt λ o → Σ (s ≡ o → ⊥) λ _ → next s o ≡ 0) →
  ∀ x y → (x ≡ y → ⊥) → next x y ≡ 0
frozen next alike (s , o , apart , stays) x y differ = trans (alike x y s o differ apart) stays
