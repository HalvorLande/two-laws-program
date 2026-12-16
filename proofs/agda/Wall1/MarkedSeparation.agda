{-# OPTIONS --safe --without-K #-}

module Wall1.MarkedSeparation where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import LawV2.SelfContainmentGenerativity using
  (¬_; ⊥; ⊥-elim; Fin; fzero; fsuc; cong; sym; trans; _≤_; z≤n; s≤s)
open import Wall1.OpenNormalization
import Wall1.FixedNeutral as F
open import Wall1.MovingNeutral using (module Simple)
import Wall1.MarkedContinuation as M

-- An ADDED joint request. In each fixed, source-independent test:
-- (1) remove all selectors from a general open expression, and
-- (2) replay the registered mixed output after that same substitution.
-- RCS-1 grants no selector-removing service. The equations below model
-- output comparisons after authentication. Even raw output equality
-- is not the Rust check for exact agreement of complete schema wires.

data Mode : Set where
  raw converted : Mode

Equal : ∀ {n} → Mode → Term n → Term n → Set
Equal raw = _≡_
Equal converted = _≈_

private
  convert : ∀ {n} d {p q : Term n} → Equal d p q → p ≈ q
  convert raw = identical
  convert converted h = h

data Mark : Set where
  slot carried : Mark

query : ∀ {n} → Mark → Sub n zero → M.Spelling → M.Equation zero
query slot σ s = M.last-slot σ s
query carried σ s = M.mixed-goal s (image σ) (image σ)

Pass : ∀ {n} → Mode → Mark → Sub n zero → Set
Pass d mark σ = ∀ s → Equal d (M.Equation.left (query mark σ s))
                            (M.Equation.right (query mark σ s))

record Suite (d : Mode) (mark : Mark) (n k : Nat) : Set where
  field
    test : Fin k → Sub n zero
    passes : ∀ i → Pass d mark (test i)
    separates : ∀ p q → (∀ i → Equal d (sub (test i) p) (sub (test i) q)) → Equal d p q
open Suite

-- The matching contracts use the same equality on both outputs.
-- Reconstructing a fresh last slot forces the image of z to equal z.
private
  passes-fixed : ∀ {n} d (σ : Sub n zero) → image σ ≡ z → Pass d slot σ
  passes-fixed raw σ e s = trans (M.unchanged s (image σ)) e
  passes-fixed converted σ e s = M.suffices σ s (identical e)

  two : ∀ {n} → Fin 2 → Sub n zero
  two fzero = F.plain
  two (fsuc fzero) = F.tagged

pair : ∀ d n → Suite d slot n 2
test (pair d n) = two
passes (pair d n) fzero = passes-fixed {n} d F.plain refl
passes (pair d n) (fsuc fzero) = passes-fixed {n} d F.tagged refl
separates (pair raw n) p q eq = F.raw-separates p q (eq fzero) (eq (fsuc fzero))
separates (pair converted n) p q eq = F.separates p q (eq fzero) (eq (fsuc fzero))

none : ∀ {d mark n} → ¬ Suite d mark n zero
none {d} {n = n} a = F.no-tests-fail n
  (λ p q → convert d (separates a p q (λ ())))

private
  only : ∀ {A : Fin 1 → Set} → A fzero → ∀ i → A i
  only a fzero = a

  not-one : ∀ {n} d → ¬ Suite d slot (suc n) 1
  not-one raw a = F.one-fails-raw (test a fzero) (passes a fzero M.literal)
    (λ p q eq → separates a p q (only {λ i → sub (test a i) p ≡ sub (test a i) q} eq))
  not-one converted a = F.one-fails (test a fzero)
    (M.requires (test a fzero) M.literal (passes a fzero M.literal))
    (λ p q eq → separates a p q (only {λ i → sub (test a i) p ≈ sub (test a i) q} eq))

at-least-two : ∀ {n k} d → Suite d slot (suc n) k → 2 ≤ k
at-least-two {k = zero} d a = ⊥-elim (none a)
at-least-two {k = 1} d a = ⊥-elim (not-one d a)
at-least-two {k = suc (suc k)} d a = s≤s (s≤s z≤n)

-- At arity zero the identity test itself removes all selectors.
no-selectors : ∀ d → Suite d slot zero 1
test (no-selectors d) _ = identity
passes (no-selectors d) _ = passes-fixed d identity refl
separates (no-selectors raw) p q h = F.zero-raw p q (h fzero)
separates (no-selectors converted) p q h = F.zero-separates p q (h fzero)

-- Carry the chosen mark as part of the comparison. One test now
-- suffices at every arity. The same test fails the last-slot comparison.
single : ∀ d n → Suite d carried n 1
test (single d n) _ = Simple.code
passes (single raw n) i s = M.unchanged s Simple.w
passes (single converted n) i s = M.repaired (Simple.code {n}) s
separates (single raw n) p q h = trans (sym (Simple.raw p))
  (trans (cong (Simple.decode n) (h fzero)) (Simple.raw q))
separates (single converted n) p q h = Simple.separates p q (h fzero)

at-least-one : ∀ {d mark n k} → Suite d mark n k → 1 ≤ k
at-least-one {k = zero} a = ⊥-elim (none a)
at-least-one {k = suc k} a = s≤s z≤n

fails-slot : ∀ {n} d → ¬ Pass d slot (Simple.code {n})
fails-slot d h with sound (convert d (h M.literal))
... | ()

-- An arbitrary code need not be a term. If its returned expression
-- passes the tests, that expression answers the generic constructor
-- query and permits every further sequence of open substitutions.
module Checked {d mark n k} {C : Set} (a : Suite d mark n k)
               (save : Term n → C) (reply : C → Term n)
               (passes-tests : ∀ t i →
                 Equal d (sub (test a i) (reply (save t))) (sub (test a i) t)) where
  correct : ∀ t → Equal d (reply (save t)) t
  correct t = separates a (reply (save t)) t (passes-tests t)

  generic-law : ∀ t → reply (save t) ≈ R t star
  generic-law t = join (convert d (correct t)) (back (beta t))

  module Return = Minimal save reply generic-law
  open Return public using (recover; retract; all-cuts)

-- One need not even be given an open candidate in advance. Two
-- selector-free answers, each only correct up to conversion, suffice.
module TwoAnswers {n} {C : Set} (save : Term n → C)
                  (plain tagged : C → Term zero)
                  (p : ∀ t → plain (save t) ≈ sub F.plain t)
                  (q : ∀ t → tagged (save t) ≈ sub F.tagged t) where
  recover : C → Term n
  recover c = F.decode n (nf (plain c)) (nf (tagged c))

  retract : ∀ t → recover (save t) ≡ nf t
  retract t rewrite sound (p t) | sound (q t) = F.recover t

  all-cuts : ∀ {m} (cs : Chain n m) t →
             resume cs (recover (save t)) ≡ nf (sub (flatten cs) t)
  all-cuts cs t rewrite retract t = replay cs t

module OneAnswer {n} {C : Set} (save : Term n → C)
                 (answer : C → Term zero)
                 (law : ∀ t → answer (save t) ≈ sub Simple.code t) where
  recover : C → Term n
  recover c = Simple.decode n (nf (answer c))

  retract : ∀ t → recover (save t) ≡ nf t
  retract t rewrite sound (law t) = Simple.recover t

  all-cuts : ∀ {m} (cs : Chain n m) t →
             resume cs (recover (save t)) ≡ nf (sub (flatten cs) t)
  all-cuts cs t rewrite retract t = replay cs t

-- A crossed contract changes the bound. Checking the mark modulo
-- beta, while retaining the other answer as RAW syntax, permits the
-- spelling R z star as a tag for z. Bare z is then free to tag a call.
module Crossed where
  -- In the opposite direction a raw slot check implies preservation
  -- up to conversion, so two tests are still required. The plain and
  -- tagged tests already pass the stronger check by pair raw n.
  raw-mark-insufficient : ∀ {n} (σ : Sub (suc n) zero) →
                          Pass raw slot σ → ¬ F.Separating σ
  raw-mark-insufficient σ h = F.one-fails σ (identical (h M.literal))

  private
    tag : ∀ {n} → Fin n → Body zero
    tag fzero = point
    tag (fsuc i) = rec neutral (tag i)

    index : ∀ n → Term zero → Fin (suc n)
    index (suc n) (R z t) = fsuc (index n t)
    index _ _ = fzero

    indexed : ∀ n (i : Fin (suc n)) x y → index n (apply (tag i) x y) ≡ i
    indexed zero fzero x y = refl
    indexed (suc n) fzero x y = refl
    indexed (suc n) (fsuc i) x y = cong fsuc (indexed n i x y)

  code : ∀ {n} → Sub n zero
  code = images (R z star) (λ i → rec neutral (rec (tag i) (rec first second)))

  passes-converted : ∀ n → Pass converted slot (code {n})
  passes-converted n s = M.suffices (code {n}) s (beta z)

  fails-raw : ∀ n → ¬ Pass raw slot (code {n})
  fails-raw n h with h M.literal
  ... | ()

  decode : ∀ n → Term zero → Term n
  decode n star = star
  decode n z = z
  decode n (R z star) = z
  decode (suc n) (R z (R k (R p q))) =
    ask (index n k) (decode (suc n) p) (decode (suc n) q)
  decode n (R a t) = R (decode n a) (decode n t)

  private
    ordinary : ∀ {n} (a : Term n) t →
               decode n (R (sub code a) t) ≡ R (decode n (sub code a)) (decode n t)
    ordinary star t = refl
    ordinary z t = refl
    ordinary (R a b) t = refl
    ordinary (ask i p q) t = refl

  round : ∀ {n} (p : Term n) → decode n (sub code p) ≡ p
  round star = refl
  round z = refl
  round (R a t) rewrite ordinary a (sub code t) | round a | round t = refl
  round {suc n} (ask i p q)
    rewrite indexed n i (sub code p) (sub code q) | round p | round q = refl

  separates-raw : ∀ n → F.RawSeparating (code {n})
  separates-raw n p q e =
    trans (sym (round p)) (trans (cong (decode n) e) (round q))

  fails-converted : ∀ n → ¬ F.Separating (code {suc n})
  fails-converted n = F.one-fails (code {suc n}) (beta z)
