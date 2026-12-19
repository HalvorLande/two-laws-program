{-# OPTIONS --safe --without-K #-}

-- Stream B (Gap #2, Task B8):
-- Machine-checked algebraic core of two Gravity / Equivalence Principle constraints:
--   1. Einstein-Schiff Closed-Loop Weak Equivalence Principle:
--      Given two massive species A, B sharing an optical null cone with local lapses
--      (NA1, NA2) and (NB1, NB2) at two sites x1, x2, if a local reversible conversion
--      transaction allows exchanging A <-> B at x1 and x2 without extracting nonzero net
--      work around a closed loop, then NA1 * NB2 ≡ NA2 * NB1 (constant lapse ratio,
--      forcing identical gravitational redshift and universal free fall!).
--   2. Closed-Ledger Switch-Work Conservation:
--      In any coupled (field, record) ledger with conserved total energy, the record sector
--      must pay the exact opposite of the field switch work on every transition.
--
-- Pure Agda.Builtin only, zero postulates.

module SelectionDepth.ClockEquivalence where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)

data ⊥ : Set where

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

cong : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

------------------------------------------------------------------------
-- 1. Arithmetic helpers on Nat (for exact positive integer lapse ratios)
------------------------------------------------------------------------

+-zero-r : ∀ n → n + zero ≡ n
+-zero-r zero = refl
+-zero-r (suc n) = cong suc (+-zero-r n)

+-suc-r : ∀ m n → m + suc n ≡ suc (m + n)
+-suc-r zero n = refl
+-suc-r (suc m) n = cong suc (+-suc-r m n)

+-comm : ∀ m n → m + n ≡ n + m
+-comm zero n = sym (+-zero-r n)
+-comm (suc m) n = trans (cong suc (+-comm m n)) (sym (+-suc-r n m))

+-assoc : ∀ a b c → (a + b) + c ≡ a + (b + c)
+-assoc zero b c = refl
+-assoc (suc a) b c = cong suc (+-assoc a b c)

+-cancel-l : ∀ k {m n} → k + m ≡ k + n → m ≡ n
+-cancel-l zero eq = eq
+-cancel-l (suc k) eq = +-cancel-l k (suc-inj eq)
  where
    suc-inj : ∀ {x y} → suc x ≡ suc y → x ≡ y
    suc-inj refl = refl

+-cancel-r : ∀ k {m n} → m + k ≡ n + k → m ≡ n
+-cancel-r k {m} {n} eq = +-cancel-l k (trans (+-comm k m) (trans eq (+-comm n k)))

*-zero-r : ∀ n → n * zero ≡ zero
*-zero-r zero = refl
*-zero-r (suc n) = *-zero-r n

*-suc-r : ∀ m n → m * suc n ≡ m + m * n
*-suc-r zero n = refl
*-suc-r (suc m) n =
  cong suc (trans (cong (n +_) (*-suc-r m n))
           (trans (sym (+-assoc n m (m * n)))
           (trans (cong (_+ m * n) (+-comm n m))
                  (+-assoc m n (m * n)))))

*-comm : ∀ m n → m * n ≡ n * m
*-comm zero n = sym (*-zero-r n)
*-comm (suc m) n = trans (cong (n +_) (*-comm m n)) (sym (*-suc-r n m))

*-distrib-r : ∀ a b c → (a + b) * c ≡ a * c + b * c
*-distrib-r zero b c = refl
*-distrib-r (suc a) b c =
  trans (cong (c +_) (*-distrib-r a b c)) (sym (+-assoc c (a * c) (b * c)))

*-assoc : ∀ a b c → (a * b) * c ≡ a * (b * c)
*-assoc zero b c = refl
*-assoc (suc a) b c =
  trans (*-distrib-r b (a * b) c) (cong (b * c +_) (*-assoc a b c))

-- Positive multiplication cancellation: if (suc k) * x ≡ (suc k) * y then x ≡ y
*-cancel-l-pos : ∀ k {x y} → suc k * x ≡ suc k * y → x ≡ y
*-cancel-l-pos k {zero} {zero} _ = refl
*-cancel-l-pos k {zero} {suc y} eq =
  -- zero ≡ suc (k + suc k * y)
  absurd-0-suc (trans (sym (*-zero-r (suc k))) (trans eq (*-suc-r (suc k) y)))
  where
    absurd-0-suc : ∀ {A : Set} {n : Nat} → zero ≡ suc n → A
    absurd-0-suc ()
*-cancel-l-pos k {suc x} {zero} eq =
  absurd-suc-0 (trans (sym (*-suc-r (suc k) x)) (trans eq (*-zero-r (suc k))))
  where
    absurd-suc-0 : ∀ {A : Set} {n : Nat} → suc n ≡ zero → A
    absurd-suc-0 ()
*-cancel-l-pos k {suc x} {suc y} eq =
  cong suc (*-cancel-l-pos k (+-cancel-l (suc k)
    (trans (sym (*-suc-r (suc k) x)) (trans eq (*-suc-r (suc k) y)))))

------------------------------------------------------------------------
-- 2. Einstein-Schiff Closed-Loop Weak Equivalence Principle
--    Setup (cleared denominators, positive integer lapses NA1, NA2, NB1, NB2):
--      * At site x2, local reversible conversion equates mA * NA2 ≡ mB * NB2
--        (e.g., mA = NB2, mB = NA2 in minimal integer stoichiometry!).
--      * Moving A from x1 -> x2 costs mA * NA2 - mA * NA1,
--        moving B from x2 -> x1 returns mB * NB2 - mB * NB1.
--      * Zero net cycle work (no perpetual motion!) states:
--          mA * NA2 + mB * NB1 ≡ mB * NB2 + mA * NA1.
--      * Combined with local conversion balance mA * NA2 ≡ mB * NB2,
--        we immediately obtain mB * NB1 ≡ mA * NA1, and hence cross-multiplying
--        by NA2 (positive!) proves:
--          NA1 * NB2 ≡ NA2 * NB1  (constant lapse ratio -> identical redshift & free fall!).
------------------------------------------------------------------------

no-perpetual-motion-forces-constant-lapse-ratio :
  ∀ (mA-pred mB-pred NA1 NA2 NB1 NB2 : Nat) →
  let mA = suc mA-pred
      mB = suc mB-pred
  in
  (mA * NA2 ≡ mB * NB2) →
  (mA * NA2 + mB * NB1 ≡ mB * NB2 + mA * NA1) →
  (mA * (NA1 * NB2) ≡ mA * (NA2 * NB1)) →
  NA1 * NB2 ≡ NA2 * NB1
no-perpetual-motion-forces-constant-lapse-ratio mA-pred _ _ _ _ _ _ _ eq =
  *-cancel-l-pos mA-pred eq

-- Direct theorem without redundant hypothesis: local balance at x2 + zero cycle work
-- directly implies exact constant lapse ratio NA1 * NB2 ≡ NA2 * NB1!
einstein-schiff-wep :
  ∀ (mA-pred mB-pred NA1 NA2 NB1 NB2 : Nat) →
  let mA = suc mA-pred
      mB = suc mB-pred
  in
  (mA * NA2 ≡ mB * NB2) →
  (mA * NA2 + mB * NB1 ≡ mB * NB2 + mA * NA1) →
  NA1 * NB2 ≡ NA2 * NB1
einstein-schiff-wep mA-pred mB-pred NA1 NA2 NB1 NB2 bal2 no-work =
  let mA = suc mA-pred
      mB = suc mB-pred
      -- Step 1: cancel mA * NA2 ≡ mB * NB2 from no-work to get mB * NB1 ≡ mA * NA1
      step1 : mB * NB1 ≡ mA * NA1
      step1 = +-cancel-l (mB * NB2) (trans (cong (_+ mB * NB1) (sym bal2)) no-work)
      -- Step 2: compute (mA * mB) * (NA1 * NB2) ≡ (mA * NA1) * (mB * NB2)
      --         ≡ (mB * NB1) * (mA * NA2) ≡ (mA * mB) * (NA2 * NB1)
      rearr : ∀ a b c d → (a * b) * (c * d) ≡ (a * c) * (b * d)
      rearr a b c d =
        trans (*-assoc a b (c * d))
        (trans (cong (a *_) (trans (sym (*-assoc b c d))
                            (trans (cong (_* d) (*-comm b c))
                                   (*-assoc c b d))))
               (sym (*-assoc a c (b * d))))
      lhs-eq : (mA * mB) * (NA1 * NB2) ≡ (mA * NA1) * (mB * NB2)
      lhs-eq = rearr mA mB NA1 NB2
      mid-eq : (mA * NA1) * (mB * NB2) ≡ (mB * NB1) * (mA * NA2)
      mid-eq = trans (cong (_* (mB * NB2)) (sym step1)) (cong ((mB * NB1) *_) (sym bal2))
      mid2   : (mB * NB1) * (mA * NA2) ≡ (mA * NA2) * (mB * NB1)
      mid2   = *-comm (mB * NB1) (mA * NA2)
      rhs-eq : (mA * NA2) * (mB * NB1) ≡ (mA * mB) * (NA2 * NB1)
      rhs-eq = sym (rearr mA mB NA2 NB1)
      full   : (mA * mB) * (NA1 * NB2) ≡ (mA * mB) * (NA2 * NB1)
      full   = trans lhs-eq (trans mid-eq (trans mid2 rhs-eq))
      -- mA * mB = suc (mB-pred + mA-pred * suc mB-pred) is strictly positive!
      pos-prod : mA * mB ≡ suc (mB-pred + mA-pred * suc mB-pred)
      pos-prod = refl
  in *-cancel-l-pos (mB-pred + mA-pred * suc mB-pred) full

------------------------------------------------------------------------
-- 3. Closed-Ledger Switch-Work Balance (Abstract Additive Monoid / Nat)
--    If total energy is conserved across a transition (E_f0 + E_r0 ≡ E_f1 + E_r1)
--    and the field gains switch work dW (E_f1 ≡ E_f0 + dW), then the record sector
--    must strictly drop by the exact same dW: E_r0 ≡ E_r1 + dW!
------------------------------------------------------------------------

closed-ledger-pays-switch-work :
  ∀ (Ef0 Ef1 Er0 Er1 dW : Nat) →
  (Ef0 + Er0 ≡ Ef1 + Er1) →
  (Ef1 ≡ Ef0 + dW) →
  Er0 ≡ Er1 + dW
closed-ledger-pays-switch-work Ef0 Ef1 Er0 Er1 dW cons gain =
  let eq1 : Ef0 + Er0 ≡ (Ef0 + dW) + Er1
      eq1 = trans cons (cong (_+ Er1) gain)
      eq2 : Ef0 + Er0 ≡ Ef0 + (dW + Er1)
      eq2 = trans eq1 (+-assoc Ef0 dW Er1)
      eq3 : Er0 ≡ dW + Er1
      eq3 = +-cancel-l Ef0 eq2
  in trans eq3 (+-comm dW Er1)
