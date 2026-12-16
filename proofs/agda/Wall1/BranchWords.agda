{-# OPTIONS --safe --without-K #-}

-- Read a direct derivation at constant Unit and point method.
-- Discard only the calls which contract. The remaining right arguments
-- are read in reverse chronological order, outside to inside.
module Wall1.BranchWords where

open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import LawV2.SelfContainmentGenerativity using
  (cong; trans; sym; _≤_; z≤n; s≤s; ≤-refl; ≤-trans)
open import Wall1.BranchPivot
open import Wall1.OpenNormalization hiding (step)
open import Wall1.TerminalRecovery using (U)
open import Wall1.DirectedEvidence using (_↝_; cast; then-do; use; reindex)
open import Wall1.ObservedProgram using (run; naturality)
open import Wall1.UnitFactors using
  (Form; pt; up; Live; pad; fork; eye; combine; form; canonical; raw; quote-live; reflect)
open import Wall1.ReplyGrammar using (Based; begin; push)
import Wall1.OpenSection as O

private variable
  n l r : Nat
  a b : Term n

Word = List Live

spine : Form → Word
spine pt = []
spine (up eye) = []
spine (up (pad b)) = b ∷ []
spine (up (fork a b)) = b ∷ spine (up a)

write : Word → U
write [] = star
write (b ∷ w) = R (write w) (raw b)

step : ∀ f b → spine (combine f (up b)) ≡ b ∷ spine f
step pt b = refl
step (up a) b = refl

parse : ∀ w → spine (form (write w)) ≡ w
parse [] = refl
parse (b ∷ w) rewrite quote-live b | step (form (write w)) b | parse w = refl

faithful : ∀ {p q} → write p ≈ write q → p ≡ q
faithful {p} {q} e = trans (sym (parse p)) (trans (cong spine (canonical e)) (parse q))

rebuild : ∀ {f} → Based f → form (write (spine f)) ≡ f
rebuild begin = refl
rebuild (push {a} b p) rewrite step a b | quote-live b | rebuild p = refl

add : Form → Word → Word
add pt w = w
add (up b) w = b ∷ w

scan : (σ : Sub n zero) → List (Term n) → Word
scan σ [] = []
scan σ (x ∷ xs) = add (form (sub σ x)) (scan σ xs)

scan-append : (σ : Sub n zero) (xs ys : List (Term n)) →
  scan σ (xs ++ ys) ≡ scan σ xs ++ scan σ ys
scan-append σ [] ys = refl
scan-append σ (x ∷ xs) ys rewrite scan-append σ xs ys with form (sub σ x)
... | pt = refl
... | up a = refl

thin : (σ : Sub n zero) (xs : List (Term n)) → len (scan σ xs) ≤ len xs
thin σ [] = z≤n
thin σ (x ∷ xs) with form (sub σ x)
... | pt = ≤-trans (thin σ xs) (inc (len xs))
  where
  inc : ∀ k → k ≤ suc k
  inc zero = z≤n
  inc (suc k) = s≤s (inc k)
... | up a = s≤s (thin σ xs)

append-use : ∀ w f → form (write (add f w)) ≡ combine (form (write w)) f
append-use w pt = refl
append-use w (up b) rewrite quote-live b = refl

eval : (σ : Sub n zero) (xs : List (Term n)) (d : U) → U
eval σ [] d = d
eval σ (x ∷ xs) d = R (eval σ xs d) (sub σ x)

eval-append : (σ : Sub n zero) (xs ys : List (Term n)) (d : U) →
  eval σ (xs ++ ys) d ≡ eval σ xs (eval σ ys d)
eval-append σ [] ys d = refl
eval-append σ (x ∷ xs) ys d rewrite eval-append σ xs ys d = refl

trace : (σ : Sub n zero) {a b : Term n} (h : a ↝ b) (d : Term n) →
  sub σ (run h d) ≡ eval σ (calls h) (sub σ d)
trace σ (cast e) d = refl
trace σ (use A t) d = refl
trace σ (then-do h k) d rewrite trace σ k (run h d) | trace σ h d =
  sym (eval-append σ (calls k) (calls h) (sub σ d))

exact : (σ : Sub n zero) (xs : List (Term n)) →
  form (write (scan σ xs)) ≡ form (eval σ xs star)
exact σ [] = refl
exact σ (x ∷ xs) rewrite append-use (scan σ xs) (form (sub σ x)) | exact σ xs = refl

answer : (h : O.Open n) (σ : Sub n zero) → U
answer h σ = run (reindex σ h) star

reads : (h : O.Open n) (σ : Sub n zero) → answer h σ ≈ write (scan σ (calls h))
reads h σ = join (identical (trans (naturality σ h star) (trace σ h star)))
  (reflect {x = eval σ (calls h) star} {y = write (scan σ (calls h))} (sym (exact σ (calls h))))

record Fits (l r : Nat) (w : Word) : Set where
  constructor fit
  field
    left right : Word
    left-bound : len left ≤ l
    right-bound : len right ≤ r
    layout : w ≡ right ++ (eye ∷ left)
open Fits public

-- One and the same cut works for the entire menu, however correlated
-- and complicated the assignments of the auxiliary operations may be.
necessary-fit : (h : O.Open n) (c : Cut (calls h)) (σ : Sub n zero) →
  image σ ≈ z → {w : Word} → answer h σ ≈ write w →
  Fits (len (pre c)) (len (post c)) w
necessary-fit h (pivot a b t eq tot) σ fresh {w} e =
  fit (scan σ a) (scan σ b) (thin σ a) (thin σ b)
      (trans (faithful (join (back e) (reads h σ)))
        (trans (cong (scan σ) tot) (trans (scan-append σ b (t ∷ a)) place)))
  where
  place : scan σ b ++ scan σ (t ∷ a) ≡ scan σ b ++ (eye ∷ scan σ a)
  place rewrite canonical (join (along σ eq) fresh) = refl
