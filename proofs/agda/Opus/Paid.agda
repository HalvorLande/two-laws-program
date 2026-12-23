{-# OPTIONS --safe --without-K #-}

-- Step 5 on trial (collab message 071).
--
--   1. One price for area is not enough. A world whose areas never respond
--      keeps the price and breaks the second law.
--   2. In the vacuum all cuts of a front cost the same, whatever their shape:
--      the second law and shifts squeeze them.
--   3. If small changes can go both ways, "never falls" means "stays".
--   4. A quantity whose steps add up the curvature beyond the cut is
--      curvature times distance.
--
-- What this does not say: that the area responds smoothly, and that the front
-- settles down in the end. Both are conditions, named in the message.
module Opus.Paid where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import LawV2.SelfContainmentGenerativity
  using (¬_; _×_; _,_; cong; sym; trans; subst; _≤_; z≤n; s≤s)

------------------------------------------------------------------------
-- 1. A price without a second law

data Cut : Set where
  near far : Cut

record World : Set₁ where
  field
    State : Set
    area visible total : State → Cut → Nat
    price : Nat

module _ (W : World) where
  open World W

  One-price : Set
  One-price = ∀ s c → total s c ≡ price * area s c + visible s c

  Second-law : Set
  Second-law = ∀ s → total s near ≤ total s far

data Two : Set where
  empty warm : Two

-- Areas never respond. In the state "warm" one unit of entropy sits between
-- the two cuts.
no-gravity : World
no-gravity = record
  { State = Two ; area = λ _ _ → 1 ; visible = seen ; total = λ s c → 1 + seen s c ; price = 1 }
  where
  seen : Two → Cut → Nat
  seen warm near = 1
  seen warm far = 0
  seen empty _ = 0

price-is-kept : One-price no-gravity
price-is-kept _ _ = refl

second-law-fails : ¬ (Second-law no-gravity)
second-law-fails law with law warm
... | s≤s ()

------------------------------------------------------------------------
-- 2. All cuts of a front cost the same in the vacuum

module _ {Shape Cost : Set} (_beyond_ : Shape → Shape → Set) (_⊑_ : Cost → Cost → Set)
  (antisym : ∀ {a b} → a ⊑ b → b ⊑ a → a ≡ b)
  (cost : Shape → Cost)
  (second-law : ∀ f g → g beyond f → cost f ⊑ cost g)
  (shift : Shape → Shape)
  (vacuum-is-shifted : ∀ f → cost (shift f) ≡ cost f)
  where

  squeezed : ∀ f g → g beyond f → shift f beyond g → cost g ≡ cost f
  squeezed f g fg gf =
    antisym (subst (cost g ⊑_) (vacuum-is-shifted f) (second-law g (shift f) gf)) (second-law f g fg)

------------------------------------------------------------------------
-- 3. Both ways means no change

module _ {Change Size : Set} (_⊑_ : Size → Size → Set)
  (antisym : ∀ {a b} → a ⊑ b → b ⊑ a → a ≡ b)
  (minus : Change → Change) (paid received : Change → Size)
  -- at first order the opposite change swaps what is paid and what is received
  (swap-paid : ∀ d → paid (minus d) ≡ received d)
  (swap-received : ∀ d → received (minus d) ≡ paid d)
  (never-falls : ∀ d → received d ⊑ paid d)
  where

  exactly-paid : ∀ d → received d ≡ paid d
  exactly-paid d =
    antisym (never-falls d)
      (subst (_⊑ received d) (swap-received d) (subst (received (minus d) ⊑_) (swap-paid d) (never-falls (minus d))))

------------------------------------------------------------------------
-- 4. Curvature times distance

data List : Set where
  [] : List
  _∷_ : Nat → List → List

-- the curvature on the points of a ray beyond the cut, nearest first
beyond : List → Nat
beyond [] = 0
beyond (r ∷ rs) = r + beyond rs

-- distance n for the nearest point, then n + 1, and so on
weighted : Nat → List → Nat
weighted n [] = 0
weighted n (r ∷ rs) = n * r + weighted (suc n) rs

private
  +-assoc : ∀ a b c → (a + b) + c ≡ a + (b + c)
  +-assoc zero b c = refl
  +-assoc (suc a) b c = cong suc (+-assoc a b c)

  +-zero : ∀ a → a + 0 ≡ a
  +-zero zero = refl
  +-zero (suc a) = cong suc (+-zero a)

  +-suc : ∀ a b → a + suc b ≡ suc (a + b)
  +-suc zero b = refl
  +-suc (suc a) b = cong suc (+-suc a b)

  +-comm : ∀ a b → a + b ≡ b + a
  +-comm zero b = sym (+-zero b)
  +-comm (suc a) b = trans (cong suc (+-comm a b)) (sym (+-suc b a))

  swap-middle : ∀ a b c d → (a + b) + (c + d) ≡ (a + c) + (b + d)
  swap-middle a b c d =
    trans (+-assoc a b (c + d))
      (trans (cong (a +_) (trans (sym (+-assoc b c d)) (trans (cong (_+ d) (+-comm b c)) (+-assoc c b d))))
        (sym (+-assoc a c (b + d))))

  one-further : ∀ n rs → weighted (suc n) rs ≡ beyond rs + weighted n rs
  one-further n [] = refl
  one-further n (r ∷ rs) =
    trans (cong ((r + n * r) +_) (one-further (suc n) rs))
      (swap-middle r (n * r) (beyond rs) (weighted (suc n) rs))

module _ (generator : List → Nat)
  -- nothing beyond the cut, nothing in the generator
  (settled : generator [] ≡ 0)
  -- moving the cut by one step changes it by all the curvature from there on
  (by-geometry : ∀ r rs → generator (r ∷ rs) ≡ beyond (r ∷ rs) + generator rs)
  where

  curvature-times-distance : ∀ rs → generator rs ≡ weighted 1 rs
  curvature-times-distance [] = settled
  curvature-times-distance (r ∷ rs) =
    trans (by-geometry r rs)
      (trans (cong (beyond (r ∷ rs) +_) (curvature-times-distance rs))
        (trans (+-assoc r (beyond rs) (weighted 1 rs))
          (trans (cong (r +_) (sym (one-further 1 rs)))
            (cong (_+ weighted 2 rs) (sym (+-zero r))))))
