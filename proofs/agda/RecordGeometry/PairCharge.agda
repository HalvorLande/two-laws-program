{-# OPTIONS --safe --cubical --guardedness #-}

module RecordGeometry.PairCharge where

open import Cubical.Foundations.Prelude hiding (_▷_)
open import Cubical.Data.Nat using (ℕ; _+_; inj-m+; znots)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Empty.Base using (⊥)

-- These are formal acts with a client-specified charge. No metric, location
-- or relation of physical influence is attached to them.
data Act : Type₀ where A B : Act

infixl 6 _▷_
data History : Type₀ where
  start : History
  _▷_ : History → Act → History

infixr 5 _++_
_++_ : History → History → History
x ++ start = x
x ++ (s ▷ c) = (x ++ s) ▷ c

depth countA charge : History → ℕ
depth start = 0
depth (x ▷ _) = 1 + depth x
countA start = 0
countA (x ▷ A) = 1 + countA x
countA (x ▷ B) = countA x
charge start = 0
charge (x ▷ A) = charge x
charge (x ▷ B) = charge x + countA x

Report State : Type₀
Report = ℕ × ℕ
State = ℕ × (ℕ × ℕ)

readout : History → Report
readout x = depth x , charge x

state : History → State
state x = depth x , countA x , charge x

-- The client receives the current report and can ask for it after any
-- finite extension. No forecast of which suffix will occur is needed.
Agrees : History → History → Type₀
Agrees x y = (s : History) → readout (x ++ s) ≡ readout (y ++ s)

-- Two tests suffice for necessity. Equality now identifies n and z.
-- Equality of the next bills z+a, z'+a' then identifies a by cancellation.
two-tests : (x y : History) → readout x ≡ readout y →
            readout (x ▷ B) ≡ readout (y ▷ B) → state x ≡ state y
two-tests x y now later i = fst (now i) , a-path i , snd (now i)
  where
  a-path : countA x ≡ countA y
  a-path = inj-m+ {m = charge x}
    (cong snd later ∙ cong (_+ countA y) (sym (cong snd now)))

necessary : (x y : History) → Agrees x y → state x ≡ state y
necessary x y same = two-tests x y (same start) (same (start ▷ B))

-- The state is executable. Only the three stored numbers and new act enter.
step : State → Act → State
step (n , a , z) A = (1 + n) , (1 + a) , z
step (n , a , z) B = (1 + n) , a , (z + a)

run : State → History → State
run q start = q
run q (s ▷ c) = step (run q s) c

project : State → Report
project (n , a , z) = n , z

run-correct : (x s : History) → run (state x) s ≡ state (x ++ s)
run-correct x start = refl
run-correct x (s ▷ A) = cong (λ q → step q A) (run-correct x s)
run-correct x (s ▷ B) = cong (λ q → step q B) (run-correct x s)

sufficient : (x y : History) → state x ≡ state y → Agrees x y
sufficient x y p s = cong project
  (sym (run-correct x s) ∙ cong (λ q → run q s) p ∙ run-correct y s)

-- Every exact code for all suffix reports must separate different reachable
-- states. A code may retain redundant distinctions between equal states.
minimal : {Code : Type₀} (encode : History → Code)
          (decode : Code → History → Report)
          (correct : (h s : History) → decode (encode h) s ≡ readout (h ++ s)) →
          (x y : History) → encode x ≡ encode y → state x ≡ state y
minimal encode decode correct x y p = necessary x y λ s →
  sym (correct x s) ∙ cong (λ q → decode q s) p ∙ correct y s

module Controls where
  AB BA ABBA BAAB : History
  AB = start ▷ A ▷ B
  BA = start ▷ B ▷ A
  ABBA = AB ▷ B ▷ A
  BAAB = BA ▷ A ▷ B

  counts : History → Report
  counts x = depth x , countA x

  -- A different interface retaining counts only can merge these histories
  -- for every suffix. The charge client distinguishes them immediately.
  counts-merge : (s : History) → counts (AB ++ s) ≡ counts (BA ++ s)
  counts-merge start = refl
  counts-merge (s ▷ A) = cong (λ (n , a) → (1 + n) , (1 + a)) (counts-merge s)
  counts-merge (s ▷ B) = cong (λ (n , a) → (1 + n) , a) (counts-merge s)

  charge-splits : readout AB ≡ readout BA → ⊥
  charge-splits eq = znots (sym (cong snd eq))

  same-now : readout (start ▷ A) ≡ readout (start ▷ B)
  same-now = refl

  split-later : Agrees (start ▷ A) (start ▷ B) → ⊥
  split-later eq = znots (sym (cong snd (eq (start ▷ B))))

  last-bit : History → ℕ
  last-bit start = 0
  last-bit (_ ▷ A) = 0
  last-bit (_ ▷ B) = 1

  distinct : ABBA ≡ BAAB → ⊥
  distinct eq = znots (cong last-bit eq)

  same-all-suffixes : Agrees ABBA BAAB
  same-all-suffixes = sufficient ABBA BAAB refl
