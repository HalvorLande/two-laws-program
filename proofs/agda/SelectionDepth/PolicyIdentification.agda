{-# OPTIONS --safe --without-K #-}

-- Paper 4. Exact identification from strict choices between two offers.
-- The paper derives the four possible rows from positive costs, positive
-- net gains and strict comparisons, with A the cheaper offer. The general
-- lower bound below uses only this row restriction. The numerical probes
-- at the end are evaluated directly, with ties excluded by computation.
module SelectionDepth.PolicyIdentification where

open import Agda.Builtin.Bool using (true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat; _<_; _+_; _*_)

data Empty : Set where

data Policy : Set where
  cheapest ratio net gross : Policy

data Choice : Set where
  A B : Choice

data Row : Set where
  AAAA AAAB AABB ABBB : Row

ask : Row → Policy → Choice
ask AAAA _ = A
ask AAAB gross = B
ask AAAB _ = A
ask AABB cheapest = A
ask AABB ratio = A
ask AABB _ = B
ask ABBB cheapest = A
ask ABBB _ = B

-- Each nonconstant row is the only row separating its adjacent pair.
data Gap : Set where
  low middle high : Gap

cut : Gap → Row
cut low = ABBB
cut middle = AABB
cut high = AAAB

lhs rhs : Gap → Policy
lhs low = cheapest
lhs middle = ratio
lhs high = net
rhs low = ratio
rhs middle = net
rhs high = gross

apart : ∀ i → lhs i ≡ rhs i → Empty
apart low ()
apart middle ()
apart high ()

data Split (i : Gap) (r : Row) : Set where
  hits : r ≡ cut i → Split i r
  misses : ask r (lhs i) ≡ ask r (rhs i) → Split i r

split : ∀ i r → Split i r
split low ABBB = hits refl
split low AAAA = misses refl
split low AAAB = misses refl
split low AABB = misses refl
split middle AABB = hits refl
split middle AAAA = misses refl
split middle AAAB = misses refl
split middle ABBB = misses refl
split high AAAB = hits refl
split high AAAA = misses refl
split high AABB = misses refl
split high ABBB = misses refl

answers : List Row → Policy → List Choice
answers [] p = []
answers (r ∷ rs) p = ask r p ∷ answers rs p

data Contains (r : Row) : List Row → Set where
  here : ∀ {rs} → Contains r (r ∷ rs)
  later : ∀ {s rs} → Contains r rs → Contains r (s ∷ rs)

Separates : List Row → Set
Separates rs = ∀ p q → answers rs p ≡ answers rs q → p ≡ q

private
  cons-eq : ∀ {x y : Choice} {xs ys : List Choice} →
            x ≡ y → xs ≡ ys → x ∷ xs ≡ y ∷ ys
  cons-eq refl refl = refl

  locate : ∀ rs i → (answers rs (lhs i) ≡ answers rs (rhs i) → Empty) →
           Contains (cut i) rs
  locate [] i ne with ne refl
  ... | ()
  locate (r ∷ rs) i ne with split i r
  ... | hits refl = here
  ... | misses same = later (locate rs i (λ p → ne (cons-eq same p)))

required : ∀ rs → Separates rs → ∀ i → Contains (cut i) rs
required rs sep i = locate rs i (λ p → apart i (sep _ _ p))

-- Three distinct cuts cannot occur in two positions. AAAA is allowed
-- everywhere. Repeated queries are allowed as well.
data AtLeastThree : List Row → Set where
  enough : ∀ {x y z rs} → AtLeastThree (x ∷ y ∷ z ∷ rs)

private
  crowded : ∀ rs → Contains ABBB rs → Contains AABB rs → Contains AAAB rs →
            AtLeastThree rs
  crowded (_ ∷ _ ∷ _ ∷ _) _ _ _ = enough
  crowded (_ ∷ _ ∷ []) here (later here) (later (later ()))
  crowded (_ ∷ _ ∷ []) here (later (later ())) _
  crowded (_ ∷ _ ∷ []) (later here) here (later (later ()))
  crowded (_ ∷ _ ∷ []) (later here) (later (later ())) _
  crowded (_ ∷ _ ∷ []) (later (later ())) _ _
  crowded (_ ∷ []) here (later ()) _
  crowded (_ ∷ []) (later ()) _ _
  crowded [] () _ _

lower-bound : ∀ rs → Separates rs → AtLeastThree rs
lower-bound rs sep = crowded rs (needed low) (needed middle) (needed high)
  where
  needed = required rs sep

no-two : ∀ r s → Separates (r ∷ s ∷ []) → Empty
no-two r s sep with lower-bound (r ∷ s ∷ []) sep
... | ()

private
  invert : ∀ {X : Set} (f : Policy → X) (d : X → Policy) →
           (∀ p → d (f p) ≡ p) → ∀ p q → f p ≡ f q → p ≡ q
  invert {X} f d correct p q same = step (f p) (f q) same (correct p) (correct q)
    where
    step : ∀ (x y : X) → x ≡ y → d x ≡ p → d y ≡ q → p ≡ q
    step x .x refl eq₁ eq₂ = common eq₁ eq₂
      where
      common : ∀ {a b c : Policy} → a ≡ b → a ≡ c → b ≡ c
      common refl refl = refl

-- Three fixed comparisons suffice. The policy is constant across probes.
battery : List Row
battery = ABBB ∷ AABB ∷ AAAB ∷ []

decode : List Choice → Policy
decode (A ∷ _) = cheapest
decode (B ∷ A ∷ _) = ratio
decode (B ∷ B ∷ A ∷ _) = net
decode _ = gross

recover : ∀ p → decode (answers battery p) ≡ p
recover cheapest = refl
recover ratio = refl
recover net = refl
recover gross = refl

three-suffice : Separates battery
three-suffice = invert (answers battery) decode recover

-- First split the four policies in half. Choose the second comparison
-- after seeing the first answer. A lone query cannot separate all four.
next : Choice → Row
next A = ABBB
next B = AAAB

identify : Choice → Choice → Policy
identify A A = cheapest
identify A B = ratio
identify B A = net
identify B B = gross

adaptive : ∀ p → let first = ask AABB p in identify first (ask (next first) p) ≡ p
adaptive cheapest = refl
adaptive ratio = refl
adaptive net = refl
adaptive gross = refl

no-one : ∀ r → Separates (r ∷ []) → Empty
no-one r sep with lower-bound (r ∷ []) sep
... | ()

-- Strict calculations for A = (12,4) and B = (20,c). Net uses addition
-- on both sides, ratio uses cross products. A tie is a separate outcome.
data Verdict : Set where
  picks : Choice → Verdict
  tie : Verdict

prefer-larger : Nat → Nat → Verdict
prefer-larger x y with x < y | y < x
... | true | _ = picks B
... | false | true = picks A
... | false | false = tie

trial : Nat → Policy → Verdict
trial c cheapest = prefer-larger c 4
trial c ratio = prefer-larger (12 * c) (20 * 4)
trial c net = prefer-larger (12 + c) (20 + 4)
trial c gross = prefer-larger 12 20

cost : Gap → Nat
cost low = 6
cost middle = 10
cost high = 13

attained : ∀ i p → trial (cost i) p ≡ picks (ask (cut i) p)
attained low cheapest = refl
attained low ratio = refl
attained low net = refl
attained low gross = refl
attained middle cheapest = refl
attained middle ratio = refl
attained middle net = refl
attained middle gross = refl
attained high cheapest = refl
attained high ratio = refl
attained high net = refl
attained high gross = refl
