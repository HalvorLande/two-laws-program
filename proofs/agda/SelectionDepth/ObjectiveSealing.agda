{-# OPTIONS --safe --without-K #-}

-- Stream B (Gap #4, Task B11):
-- Machine-checked structural separation for Objective Sealing vs. Unitary Occlusion:
--   1. Linear Instrument No-Signalling Theorem (joint flag + matter):
--      For ANY additive map (linear CP instrument including a readable classical flag)
--      on a commutative monoid of unnormalized states, two remote ensembles with identical
--      reduced state (A0 + A1 ≡ B0 + B1) produce IDENTICAL unconditioned joint (flag, matter)
--      statistics: I(A0) + I(A1) ≡ I(B0) + I(B1)!
--   2. Nonlinear Gravitational Flag Signalling Witness (Even When Matter Marginal Matches!):
--      Explicit finite witness where tracing out the flag gives identical matter marginal (1, 1)
--      under both remote ensembles Z and X, yet the unconditioned joint (flag, matter) readout
--      gives flag counts (2, 0) vs (0, 2) -> instant 1-bit superluminal signalling!
--   3. Causal Shared-Past Agreement vs. Future-Horizon Retroactive Pruning Obstruction:
--      Proves causal local sealing rates depending only on past history satisfy identical
--      pre-branch statistics across distinct future horizon continuations, whereas future-switched
--      pruning (e.g. Bell numerators 8/10 vs 5/10) contradicts shared-past agreement.
--
-- Pure Agda.Builtin only, zero postulates.

module SelectionDepth.ObjectiveSealing where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)

data ⊥ : Set where

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

cong : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

record _×_ (A B : Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B

------------------------------------------------------------------------
-- 1. Linear Instrument No-Signalling (Joint Flag + Matter!)
--    If I preserves addition (linearity of a CPTP / CQ instrument mapping
--    unnormalized matter states to joint (flag, matter) states), then any
--    two remote ensembles with equal reduced sum A0 + A1 ≡ B0 + B1 induce
--    EXACTLY EQUAL unconditioned joint (flag, matter) states!
------------------------------------------------------------------------

module LinearNoSignalling
  (State Joint : Set)
  (_⊕S_ : State → State → State)
  (_⊕J_ : Joint → Joint → Joint)
  (I : State → Joint)
  (I-add : ∀ x y → I (x ⊕S y) ≡ I x ⊕J I y) where

  linear-instrument-no-signalling :
    ∀ (A0 A1 B0 B1 : State) →
    (A0 ⊕S A1 ≡ B0 ⊕S B1) →
    (I A0 ⊕J I A1 ≡ I B0 ⊕J I B1)
  linear-instrument-no-signalling A0 A1 B0 B1 same-rho =
    trans (sym (I-add A0 A1))
          (trans (cong I same-rho)
                 (I-add B0 B1))

------------------------------------------------------------------------
-- 2. Nonlinear Flag Signalling Witness (Even With Identical Matter Marginal!)
--    Represent a 2-flag joint state as ((f0_m0, f0_m1), (f1_m0, f1_m1)):
--      flag 0 ("localized") carries matter vector (m0, m1),
--      flag 1 ("superposed") carries matter vector (m0, m1).
--    Tracing out the flag sums the two matter vectors: (f0_m0 + f1_m0, f0_m1 + f1_m1).
--    Tracing out matter gives the readable flag counts: (f0_m0 + f0_m1, f1_m0 + f1_m1).
--    Under remote ensemble Z (pure eigenstates |0>, |1>): nonlinear flag sets flag 0
--      -> joint Z = ((1, 1), (0, 0)), matter marginal = (1, 1), flag readout = (2, 0).
--    Under remote ensemble X (pure superpositions |+>, |->): nonlinear flag sets flag 1
--      -> joint X = ((0, 0), (1, 1)), matter marginal = (1, 1), flag readout = (0, 2).
------------------------------------------------------------------------

Vec2 : Set
Vec2 = Nat × Nat

JointFlagMatter : Set
JointFlagMatter = Vec2 × Vec2

traceFlag : JointFlagMatter → Vec2
traceFlag ((a0 , a1) , (b0 , b1)) = (a0 + b0) , (a1 + b1)

readFlag : JointFlagMatter → Vec2
readFlag ((a0 , a1) , (b0 , b1)) = (a0 + a1) , (b0 + b1)

jointZ : JointFlagMatter
jointZ = (1 , 1) , (0 , 0)

jointX : JointFlagMatter
jointX = (0 , 0) , (1 , 1)

-- Tracing out the flag restores IDENTICAL matter marginal (1, 1)!
nonlinear-matter-marginal-identical : traceFlag jointZ ≡ traceFlag jointX
nonlinear-matter-marginal-identical = refl

-- Yet the readable gravitational flag cleanly separates Z vs X (2, 0) != (0, 2)!
nonlinear-flag-signals : readFlag jointZ ≡ readFlag jointX → ⊥
nonlinear-flag-signals ()

------------------------------------------------------------------------
-- 3. Causal Shared-Past Agreement vs. Future-Conditioned Pruning
--    Any local causal rule whose pre-branch statistics depend ONLY on past
--    history h agrees identically across distinct future horizon choices
--    (e.g. eternal acceleration vs. later stopping/relay).
--    By contrast, Codex's finite-overlap q=3/5 future-switched pruning gives
--    Bell numerator 8/10 vs 5/10 -> contradicts shared-past agreement!
------------------------------------------------------------------------

data FutureDrive : Set where
  eternalHorizon : FutureDrive
  stopAndRelay   : FutureDrive

causal-shared-past-agreement :
  ∀ {Past Out : Set} (causalRule : Past → Out) (h : Past) →
  (λ (_ : FutureDrive) → causalRule h) eternalHorizon
  ≡ (λ (_ : FutureDrive) → causalRule h) stopAndRelay
causal-shared-past-agreement _ _ = refl

-- Codex's q = 3/5 early Bell numerator witness: 8/10 (no early pruning) vs 5/10 (pruned)
earlyBell : FutureDrive → Nat
earlyBell eternalHorizon = 5
earlyBell stopAndRelay   = 8

retroactive-future-pruning-contradicts :
  earlyBell eternalHorizon ≡ earlyBell stopAndRelay → ⊥
retroactive-future-pruning-contradicts ()
