{-# OPTIONS --safe --without-K #-}

-- The constructor equation closes the section argument alone.
-- The other operation symbols are still formal parameters.
module Wall1.OpenSection where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero)
open import LawV2.SelfContainmentGenerativity using
  (Fin; fzero; _×_; _,_; ¬_; ⊥-elim; cong; sym; trans)
open import Wall1.OpenNormalization hiding (necessary; sufficient)
open import Wall1.DirectedEvidence using (_↝_; cast; use; then-do; reindex)
open import Wall1.ObservedProgram using (run; naturality)
open import Wall1.TerminalRecovery using (U; _[_]; collapse)
open import Wall1.UseSection using (Section)

private
  variable
    n m : Nat
    a b t : Term n

Open : Nat → Set
Open n = star {n} ↝ z

close-z : Sub n n
close-z = images star (λ i → call i first second)

Compute : Open n → Set
Compute h = sub close-z (run h star) ≈ star

erase : Sub n zero
erase = images z (λ _ → point)

section : Open n → Section
section h = reindex erase h

-- No occurrence, even beneath a redex. The right child erased by
-- constructor beta can itself have reduced only to the point.
data NoAsk {n} : Term n → Set where
  pt : NoAsk star
  arg : NoAsk z
  node : ∀ {a b : Term n} → NoAsk a → NoAsk b → NoAsk (R a b)

split : R a b ≈ star → (a ≈ star) × (b ≈ star)
split {a = a} {b = b} h with invert (nf a) (nf b) (sound h)
  where
  invert : ∀ {n} (a b : Term n) → contract a b ≡ star → (a ≡ star) × (b ≡ star)
  invert a star e = e , refl
  invert a z ()
  invert a (R _ _) ()
  invert a (ask _ _ _) ()
... | l , r = complete a star l , complete b star r

private
  -- Either still-open operations or a single neutral in their place
  -- suffice. The test only needs each call to keep a non-point head.
  reveal : (σ : Sub n m) → (∀ i a b → ¬ (apply (body σ i) a b ≈ star)) →
           (t : Term n) → sub σ t ≈ star → NoAsk t
  reveal σ live star e = pt
  reveal σ live z e = arg
  reveal σ live (R a b) e with split e
  ... | l , r = node (reveal σ live a l) (reveal σ live b r)
  reveal σ live (ask i a b) e = ⊥-elim (live i (sub σ a) (sub σ b) e)

  open-call : ∀ {n} (i : Fin n) a b → ¬ (ask i a b ≈ star)
  open-call i a b e with sound e
  ... | ()

  clear : NoAsk t → sub close-z t ≈ star
  clear pt = same
  clear arg = same
  clear (node a b) = join (under (clear a) (clear b)) (beta star)

-- This concerns the observed Unit term. The proof syntax may still
-- contain calls in motives or in intermediate indices.
no-asks : (h : Open n) → Compute h → NoAsk (run h star)
no-asks h = reveal close-z open-call (run h star)

sufficient : (h : Open n) → NoAsk (run h star) → Compute h
sufficient h = clear

-- Testing the method at the point already forces computation at every
-- Unit method. Each successive right child must reduce to the point.
private
  returns : (h : a ↝ b) (d : Term n) → run h d ≈ star →
            (d ≈ star) × (∀ u → run h u ≈ u)
  returns (cast _) d e = e , (λ u → same)
  returns (use _ t) d e with split e
  ... | l , r = l , (λ u → join (under same r) (beta u))
  returns (then-do g h) d e with returns h (run g d) e
  ... | f , h-id with returns g d f
  ... | r , g-id = r , (λ u → join (h-id (run g u)) (g-id u))

compute-unit : (h : Open n) → Compute h → (d : Term n) → run (reindex close-z h) d ≈ d
compute-unit h e with returns (reindex close-z h) star
  (join (identical (naturality close-z h star)) e)
... | _ , law = law

-- Raw equality also holds with operation symbols in the target.
plug : (σ : Sub n m) → Sub zero m
plug σ = images (image σ) (λ ())

private
  replace-raw : (σ : Sub n m) {t : Term n} → NoAsk t →
                sub σ t ≡ sub (plug σ) (sub erase t)
  replace-raw σ pt = refl
  replace-raw σ arg = refl
  replace-raw σ (node l r) rewrite replace-raw σ l | replace-raw σ r = refl

factor-open : (h : Open n) → Compute h → (σ : Sub n m) →
              run (reindex σ h) star ≡ sub (plug σ) (run (section h) star)
factor-open h e σ = trans (naturality σ h star)
  (trans (replace-raw σ (no-asks h e))
         (cong (sub (plug σ)) (sym (naturality erase h star))))

factor-raw : (h : Open n) → Compute h → (σ : Sub n zero) →
             run (reindex σ h) star ≡ run (section h) star [ image σ ]
factor-raw h e σ = factor-open h e σ

factor : (h : Open n) → Compute h → (σ : Sub n zero) →
         run (reindex σ h) star ≈ run (section h) star [ image σ ]
factor h e σ = identical (factor-raw h e σ)

-- Test all operations at one common fresh neutral, while z goes to *.
probe : Sub n zero
probe = images star (λ _ → neutral)

detect : (h : Open n) → run (reindex probe h) star ≈ star → Compute h
detect h e = clear (reveal probe live (run h star)
  (join (back (identical (naturality probe h star))) e))
  where
  live : ∀ {n} (i : Fin n) (a b : U) → ¬ (z {zero} ≈ star)
  live i a b e with sound e
  ... | ()

-- At the probe the argument is the point. Every unary pattern
-- therefore collapses, irrespective of which pattern was supplied.
unary-necessary : (h : Open n) (p : U) →
                  ((σ : Sub n zero) → run (reindex σ h) star ≈ p [ image σ ]) →
                  Compute h
unary-necessary h p f = detect h (join (f probe) (collapse p same))

necessary : (h : Open n) →
            ((σ : Sub n zero) → run (reindex σ h) star ≈ run (section h) star [ image σ ]) →
            Compute h
necessary h = unary-necessary h (run (section h) star)

-- Equivalent criterion for arbitrary external readers. If changing
-- operations while retaining the same argument never changes the reply,
-- the two tests below agree. One always succeeds.
Independent : Open n → Set
Independent {n} h = (σ τ : Sub n zero) → image σ ≡ image τ →
                    run (reindex σ h) star ≈ run (reindex τ h) star

independent : (h : Open n) → Compute h → Independent h
independent h e σ τ eq = join (factor h e σ)
  (join (identical (cong (λ t → run (section h) star [ t ]) eq)) (back (factor h e τ)))

all-point : Sub n zero
all-point = images star (λ _ → point)

cheap : (h : Open n) → run (reindex all-point h) star ≈ star
cheap h = join (identical (naturality all-point h star)) (all (run h star))
  where
  all : ∀ {n} (t : Term n) → sub all-point t ≈ star
  all star = same
  all z = same
  all (R a b) = join (under (all a) (all b)) (beta star)
  all (ask _ _ _) = same

independence-necessary : (h : Open n) → Independent h → Compute h
independence-necessary h e = detect h (join (e probe all-point refl) (cheap h))

module Simultaneous where
  bad : Open 1
  bad = then-do (use point (ask fzero star star)) (use first z)

  passes : run (reindex all-point bad) star ≈ star
  passes = cheap bad

  fails : ¬ Compute bad
  fails e with sound e
  ... | ()

  same-argument : image (all-point {1}) ≡ image (probe {1})
  same-argument = refl

  different : ¬ (run (reindex all-point bad) star ≈ run (reindex probe bad) star)
  different e = fails (detect bad (join (back e) passes))
