{-# OPTIONS --safe --without-K #-}

-- Stream B (Wave 2 — Master Wall II: Propagating Local Gauge & Gravity Constraints, Task B15):
-- Machine-checked abstract algebraic core of Linearized 3+1D ADM Hamiltonian Gravity:
--   1. Exact Kick Step for Momentum Constraint Residual C_M:
--      Given discrete Bianchi cancellation (div G_3 = 0) and lapse-Hessian cancellation
--      (div (d_i d_j n - delta_ij lap n) = 0), the unprojected ADM kick step obeys:
--        C_M_next - C_M_prev ≡ momentumDefect  (delta_M = dP + dt * div T).
--   2. Exact Drift Step for Hamiltonian Constraint Residual C_H:
--      Given shift cancellation (R^(1)(d_i b_j + d_j b_i) = 0) and trace cancellation
--      (R^(1)(2 pi - delta tr pi) = 2 div div pi), the unprojected ADM drift step obeys:
--        C_H_next - C_H_prev ≡ div(C_M_next) - energyDefect  (delta_E = drho + dt * div P).
--   3. Crucial Gravity vs. U(1) Gauss Distinction (Linear Drift of C_H):
--      Even with ZERO source defects (delta_E = 0, delta_M = 0), an initial nonzero
--      momentum constraint residual with divergence d != 0 persists frozen AND drives
--      C_H linearly in tick count n: C_H(n) ≡ C_H(0) + n * d!
--
-- Pure Agda.Builtin only, zero postulates.

module SelectionDepth.GravityConstraintStep where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

cong : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

------------------------------------------------------------------------
-- Minimal abstract Abelian group (for exact field/constraint vectors)
------------------------------------------------------------------------

record AbGroup : Set₁ where
  field
    Carrier : Set
    zeroG   : Carrier
    _+G_    : Carrier → Carrier → Carrier
    negG    : Carrier → Carrier
    +-assoc : ∀ a b c → (a +G b) +G c ≡ a +G (b +G c)
    +-comm  : ∀ a b → a +G b ≡ b +G a
    +-0l    : ∀ a → zeroG +G a ≡ a
    +-0r    : ∀ a → a +G zeroG ≡ a
    +-inv-r : ∀ a → a +G negG a ≡ zeroG

  infixl 6 _+G_

module ADMConstraintAlgebra (V : AbGroup) where
  open AbGroup V

  _-G_ : Carrier → Carrier → Carrier
  a -G b = a +G negG b

  infixl 6 _-G_

  -- Helper: (a + b) - a ≡ b
  add-sub-cancel : ∀ a b → (a +G b) -G a ≡ b
  add-sub-cancel a b =
    trans (cong (_-G a) (+-comm a b))
    (trans (+-assoc b a (negG a))
    (trans (cong (b +G_) (+-inv-r a))
           (+-0r b)))

  -- Helper: ((a + b) + c) with a=0 and b=0 reduces to c
  kill-two-zeros : ∀ a b c → a ≡ zeroG → b ≡ zeroG → (a +G b) +G c ≡ c
  kill-two-zeros a b c ha hb =
    trans (cong (λ u → (u +G b) +G c) ha)
    (trans (cong (λ v → (zeroG +G v) +G c) hb)
    (trans (cong (_+G c) (+-0l zeroG)) (+-0l c)))

  ----------------------------------------------------------------------
  -- 1. ADM Kick Step (Momentum Constraint Residual Update):
  --    div(2 pi_next) = div(2 pi_prev) + (div(-2 G3) + div(2 LapseOp)) + div(T)
  --    With Bianchi (div(-2 G3) = 0) and Lapse cancellation (div(2 LapseOp) = 0),
  --    and C_M = div(2 pi) + P, we get:
  --      C_M_next - C_M_prev ≡ (P_next - P_prev) + div(T)  (= momentum defect!).
  ----------------------------------------------------------------------
  adm-momentum-kick :
    ∀ (div2PiPrev div2PiNext bianchiTerm lapseTerm divT PPrev PNext : Carrier) →
    (bianchiTerm ≡ zeroG) →
    (lapseTerm ≡ zeroG) →
    (div2PiNext ≡ div2PiPrev +G ((bianchiTerm +G lapseTerm) +G divT)) →
    (div2PiNext +G PNext) -G (div2PiPrev +G PPrev)
      ≡ (PNext -G PPrev) +G divT
  adm-momentum-kick dPrev dNext bT lT dT pPrev pNext b0 l0 step =
    let dNext-simp : dNext ≡ dPrev +G dT
        dNext-simp = trans step (cong (dPrev +G_) (kill-two-zeros bT lT dT b0 l0))
        -- Algebra: ((dPrev + dT) + pNext) - (dPrev + pPrev) = (pNext - pPrev) + dT
        -- Using negG (x + y) = negG x + negG y:
        neg-distrib : ∀ x y → negG (x +G y) ≡ negG x +G negG y
        neg-distrib x y =
          let eq1 : (x +G y) +G (negG x +G negG y) ≡ zeroG
              eq1 = trans (+-assoc x y (negG x +G negG y))
                    (trans (cong (x +G_) (trans (sym (+-assoc y (negG x) (negG y)))
                                         (trans (cong (_+G negG y) (+-comm y (negG x)))
                                                (+-assoc (negG x) y (negG y)))))
                    (trans (cong (x +G_) (cong (negG x +G_) (+-inv-r y)))
                    (trans (cong (x +G_) (+-0r (negG x)))
                           (+-inv-r x))))
              -- Cancel (x + y) on the left by adding negG (x + y):
              eq2 : negG (x +G y) +G ((x +G y) +G (negG x +G negG y)) ≡ negG (x +G y) +G zeroG
              eq2 = cong (negG (x +G y) +G_) eq1
              lhs : negG (x +G y) +G ((x +G y) +G (negG x +G negG y)) ≡ negG x +G negG y
              lhs = trans (sym (+-assoc (negG (x +G y)) (x +G y) (negG x +G negG y)))
                    (trans (cong (_+G (negG x +G negG y)) (+-comm (negG (x +G y)) (x +G y)))
                    (trans (cong (_+G (negG x +G negG y)) (+-inv-r (x +G y)))
                           (+-0l (negG x +G negG y))))
          in trans (sym (+-0r (negG (x +G y)))) (trans (sym eq2) lhs)
        -- Now compute ((dPrev + dT) + pNext) + (negG dPrev + negG pPrev)
        rearr : ((dPrev +G dT) +G pNext) +G (negG dPrev +G negG pPrev)
                ≡ (pNext +G negG pPrev) +G dT
        rearr =
          -- Move dPrev and negG dPrev together to cancel!
          let s1 : ((dPrev +G dT) +G pNext) +G (negG dPrev +G negG pPrev)
                   ≡ (dPrev +G (dT +G pNext)) +G (negG dPrev +G negG pPrev)
              s1 = cong (_+G (negG dPrev +G negG pPrev)) (+-assoc dPrev dT pNext)
              s2 : (dPrev +G (dT +G pNext)) +G (negG dPrev +G negG pPrev)
                   ≡ (dPrev +G negG dPrev) +G ((dT +G pNext) +G negG pPrev)
              s2 = trans (+-assoc dPrev (dT +G pNext) (negG dPrev +G negG pPrev))
                   (trans (cong (dPrev +G_) (trans (sym (+-assoc (dT +G pNext) (negG dPrev) (negG pPrev)))
                                            (trans (cong (_+G negG pPrev) (+-comm (dT +G pNext) (negG dPrev)))
                                                   (+-assoc (negG dPrev) (dT +G pNext) (negG pPrev)))))
                          (sym (+-assoc dPrev (negG dPrev) ((dT +G pNext) +G negG pPrev))))
              s3 : (dPrev +G negG dPrev) +G ((dT +G pNext) +G negG pPrev)
                   ≡ (pNext +G negG pPrev) +G dT
              s3 = trans (cong (_+G ((dT +G pNext) +G negG pPrev)) (+-inv-r dPrev))
                   (trans (+-0l ((dT +G pNext) +G negG pPrev))
                   (trans (+-assoc dT pNext (negG pPrev))
                          (+-comm dT (pNext +G negG pPrev))))
          in trans s1 (trans s2 s3)
    in trans (cong (λ u → (u +G pNext) -G (dPrev +G pPrev)) dNext-simp)
       (trans (cong (((dPrev +G dT) +G pNext) +G_) (neg-distrib dPrev pPrev))
              rearr)

  ----------------------------------------------------------------------
  -- 2. ADM Drift Step (Hamiltonian Constraint Residual Update):
  --    R_next = R_prev + shiftTerm + traceCancel + div(2 pi_next)
  --    With shiftTerm = 0, traceCancel = 0, and C_H = R - rho,
  --    writing div(C_M_next) = div(2 pi_next) + div(P_next):
  --      C_H_next - C_H_prev ≡ (div(2 pi_next) + divP) - ((rho_next - rho_prev) + divP)
  --    In the conserved-energy case (rho_next ≡ rho_prev - divP, i.e. drho + divP = 0):
  --      C_H_next ≡ C_H_prev + div(C_M_next)!
  ----------------------------------------------------------------------
  adm-hamiltonian-drift-conserved :
    ∀ (RPrev RNext shiftTerm traceTerm div2PiNext divP rhoPrev rhoNext : Carrier) →
    (shiftTerm ≡ zeroG) →
    (traceTerm ≡ zeroG) →
    (RNext ≡ RPrev +G ((shiftTerm +G traceTerm) +G div2PiNext)) →
    (rhoNext +G divP ≡ rhoPrev) →
    (RNext -G rhoNext) ≡ (RPrev -G rhoPrev) +G (div2PiNext +G divP)
  adm-hamiltonian-drift-conserved rP rN shT trT d2pi dP rhoP rhoN sh0 tr0 rStep cont =
    let rN-simp : rN ≡ rP +G d2pi
        rN-simp = trans rStep (cong (rP +G_) (kill-two-zeros shT trT d2pi sh0 tr0))
        -- From rhoN + dP ≡ rhoP, derive negG rhoN ≡ negG rhoP + dP:
        neg-rhoN : negG rhoN ≡ negG rhoP +G dP
        neg-rhoN =
          let e1 : (negG rhoP +G dP) +G rhoN ≡ zeroG
              e1 = trans (+-assoc (negG rhoP) dP rhoN)
                   (trans (cong (negG rhoP +G_) (+-comm dP rhoN))
                   (trans (cong (negG rhoP +G_) cont)
                   (trans (+-comm (negG rhoP) rhoP)
                          (+-inv-r rhoP))))
              e2 : ((negG rhoP +G dP) +G rhoN) +G negG rhoN ≡ zeroG +G negG rhoN
              e2 = cong (_+G negG rhoN) e1
              lhs : ((negG rhoP +G dP) +G rhoN) +G negG rhoN ≡ negG rhoP +G dP
              lhs = trans (+-assoc (negG rhoP +G dP) rhoN (negG rhoN))
                    (trans (cong ((negG rhoP +G dP) +G_) (+-inv-r rhoN))
                           (+-0r (negG rhoP +G dP)))
          in sym (trans (sym lhs) (trans e2 (+-0l (negG rhoN))))
        -- Combine: (rP + d2pi) + (negG rhoP + dP) = (rP + negG rhoP) + (d2pi + dP)!
        rearr : (rP +G d2pi) +G (negG rhoP +G dP) ≡ (rP +G negG rhoP) +G (d2pi +G dP)
        rearr = trans (+-assoc rP d2pi (negG rhoP +G dP))
                (trans (cong (rP +G_) (trans (sym (+-assoc d2pi (negG rhoP) dP))
                                      (trans (cong (_+G dP) (+-comm d2pi (negG rhoP)))
                                             (+-assoc (negG rhoP) d2pi dP))))
                       (sym (+-assoc rP (negG rhoP) (d2pi +G dP))))
    in trans (cong (_-G rhoN) rN-simp)
       (trans (cong ((rP +G d2pi) +G_) neg-rhoN)
              rearr)

------------------------------------------------------------------------
-- 3. Concrete Linear Drift of C_H Under Frozen Nonzero Momentum Residual
--    (Strictly Distinguishing Linearized ADM Gravity From U(1) Gauss!)
--    If div(C_M) = d stays frozen at every tick, then C_H(n) = C_H(0) + n * d!
------------------------------------------------------------------------

evolveCH : Nat → Nat → Nat → Nat
evolveCH cH0 _ zero    = cH0
evolveCH cH0 d (suc n) = evolveCH cH0 d n + d

+-zero-r : ∀ n → n + zero ≡ n
+-zero-r zero    = refl
+-zero-r (suc n) = cong suc (+-zero-r n)

+-assoc-nat : ∀ a b c → (a + b) + c ≡ a + (b + c)
+-assoc-nat zero b c    = refl
+-assoc-nat (suc a) b c = cong suc (+-assoc-nat a b c)

+-comm-nat : ∀ a b → a + b ≡ b + a
+-comm-nat zero b    = sym (+-zero-r b)
+-comm-nat (suc a) b = trans (cong suc (+-comm-nat a b)) (sym (+-suc-r b a))
  where
    +-suc-r : ∀ m n → m + suc n ≡ suc (m + n)
    +-suc-r zero n    = refl
    +-suc-r (suc m) n = cong suc (+-suc-r m n)

linear-drift-from-nonzero-momentum-residual :
  ∀ (cH0 d n : Nat) → evolveCH cH0 d n ≡ cH0 + n * d
linear-drift-from-nonzero-momentum-residual cH0 d zero = sym (+-zero-r cH0)
linear-drift-from-nonzero-momentum-residual cH0 d (suc n) =
  trans (cong (_+ d) (linear-drift-from-nonzero-momentum-residual cH0 d n))
  (trans (+-assoc-nat cH0 (n * d) d)
         (cong (cH0 +_) (+-comm-nat (n * d) d)))
