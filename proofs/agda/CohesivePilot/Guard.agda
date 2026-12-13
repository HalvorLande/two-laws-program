{-# OPTIONS --safe --cubical --guardedness #-}

module CohesivePilot.Guard where

open import Cubical.Foundations.Prelude hiding (empty)
open import Cubical.Foundations.Equiv using (isEquiv; equiv-proof)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Unit.Base using (Unit; tt)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)

-- The empty-type obstruction needs only the empty instance of Löb
-- and the forward comparison at that one type.
direct-obstruction : {D LaterEmpty : Type₀} → D →
  ((LaterEmpty → ⊥) → ⊥) → (LaterEmpty → D → ⊥) → ⊥
direct-obstruction d lob compare = lob (λ x → compare x d)

-- The part of binary product preservation needed here is that
-- N(empty) × N(A) → N(empty) is an equivalence, as the original
-- projection empty × A → empty was. Cardinality equality is insufficient.
module Collapse (N : Type₀ → Type₀)
                (lob : (N (N ⊥) → N ⊥) → N ⊥)
                (μ₀ : N (N ⊥) → N ⊥)
                (projects : (A : Type₀) →
                    isEquiv (λ (z : N ⊥ × N A) → fst z)) where
  p : N ⊥
  p = lob μ₀

  all-contractible : (A : Type₀) → isContr (N A)
  all-contractible A =
    snd (fst center) ,
    λ x → cong (λ u → snd (fst u)) (contracts ((p , x) , refl))
    where
    center = fst (equiv-proof (projects A) p)
    contracts = snd (equiv-proof (projects A) p)

-- An inverse chain of types. We keep adjacent squares explicitly.
-- No assumption of discreteness, smoothness, or nilpotence is needed.
record Tower : Type₁ where
  field
    at : ℕ → Type₀
    res : (n : ℕ) → at (suc n) → at n
open Tower public

record Map (A B : Tower) : Type₀ where
  field
    run : (n : ℕ) → at A n → at B n
    square : (n : ℕ) (x : at A (suc n)) →
      res B n (run (suc n) x) ≡ run n (res A n x)
open Map public

record Section (A : Tower) : Type₀ where
  field
    val : (n : ℕ) → at A n
    restricts : (n : ℕ) → res A n (val (suc n)) ≡ val n
open Section public

constant : Type₀ → Tower
at (constant X) _ = X
res (constant X) _ x = x

empty : Tower
empty = constant ⊥

-- D_n may be fixed, or vary with n. The step maps are stipulated,
-- not inferred from the existence of the clock.
record Probes : Type₁ where
  field
    D : ℕ → Type₀
    step : (n : ℕ) → D n → D (suc n)
    origin : (n : ℕ) → D n
    based : (n : ℕ) → step n (origin n) ≡ origin (suc n)
open Probes public

fixed : (U : Type₀) → U → Probes
D (fixed U u) _ = U
step (fixed U u) _ d = d
origin (fixed U u) _ = u
based (fixed U u) _ = refl

delay : Tower → Tower
at (delay A) zero = Unit
at (delay A) (suc n) = at A n
res (delay A) zero _ = tt
res (delay A) (suc n) = res A n

module Test (δ : Probes) where
  -- A levelwise power with restriction in both the target and the probe.
  -- For varying probes this is a definition, not an internal exponential
  -- of the entire category of towers.
  P : Tower → Tower
  at (P A) n = D δ n → at A n
  res (P A) n f d = res A n (f (step δ n d))

  N : Tower → Tower
  N A = delay (P A)

  eval : (A : Tower) → Map (P A) A
  run (eval A) n f = f (origin δ n)
  square (eval A) n f = cong (λ d → res A n (f d)) (sym (based δ n))

  -- A guard sends present values to constant probes of the previous stage.
  next : (A : Tower) → Map A (N A)
  run (next A) zero _ = tt
  run (next A) (suc n) x _ = res A n x
  square (next A) zero x = refl
  square (next A) (suc n) x = refl

  -- A map out of the guard can be solved simultaneously at all depths.
  -- The result is a compatible section, not a fixed point on each isolated
  -- stage with the clock forgotten.
  module Fix {A : Tower} (f : Map (N A) A) where
    x : (n : ℕ) → at A n
    x zero = run f zero tt
    x (suc n) = run f (suc n) (λ _ → x n)

    coherent : (n : ℕ) → res A n (x (suc n)) ≡ x n
    coherent zero = square f zero (λ _ → x zero)
    coherent (suc n) =
      square f (suc n) (λ _ → x (suc n)) ∙
      cong (run f (suc n)) (funExt (λ _ → coherent n))

    solution : Section A
    val solution = x
    restricts solution = coherent

    equation : (n : ℕ) → run f n (run (next A) n (x n)) ≡ x n
    equation zero = refl
    equation (suc n) = cong (run f (suc n)) (funExt (λ _ → coherent n))

    -- Uniqueness of values. No claim that higher coherence proofs coincide.
    unique : (s : Section A) →
      ((n : ℕ) → run f n (run (next A) n (val s n)) ≡ val s n) →
      (n : ℕ) → val s n ≡ x n
    unique s eq zero = sym (eq zero)
    unique s eq (suc n) =
      sym (eq (suc n)) ∙
      cong (run f (suc n)) (funExt (λ _ → restricts s n ∙ unique s eq n))

  no-unguarded-lob : (Map (P empty) empty → Section empty) → ⊥
  no-unguarded-lob lob = val (lob (eval empty)) zero

  no-fusion : Map (N empty) (P empty) → ⊥
  no-fusion f = run f zero tt (origin δ zero)

  no-multiplication : Map (N (N empty)) (N empty) → ⊥
  no-multiplication f = run f 1 (λ _ → tt) (origin δ zero)
