{-# OPTIONS --safe --without-K #-}

-- A direct implementation for every common layout. Auxiliary symbols
-- in OpenNormalization are binary. Only the first input is used here,
-- and the actual assigned bodies have no ambient neutral or globals.
module Wall1.BranchPlan where

open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import LawV2.SelfContainmentGenerativity using
  (cong; sym; trans; Fin; fzero; fsuc; _≤_; s≤s; z≤n; ≤-refl; ≤-trans)
open import Wall1.BranchPivot
open import Wall1.BranchWords hiding (layout)
open import Wall1.OpenNormalization
open import Wall1.TerminalRecovery using (U)
open import Wall1.DirectedEvidence using (_↝_; cast; use; then-do; reindex)
open import Wall1.UnitFactors using (Live; eye; pad; fork; form; quote-live; raw)
import Wall1.OpenSection as O
import Wall1.UseSection as S

private variable n k l r : Nat

-- Use one distinct callback name per optional call.
holes : (k : Nat) → (Fin k → Fin n) → List (Term n)
holes zero f = []
holes (suc k) f = ask (f fzero) z star ∷ holes k (λ i → f (fsuc i))

number : (k : Nat) (f : Fin k → Fin n) → len (holes k f) ≡ k
number zero f = refl
number (suc k) f = cong suc (number k (λ i → f (fsuc i)))

-- Two disjoint banks of optional calls.
early : (l r : Nat) → Fin l → Fin (l + r)
early (suc l) r fzero = fzero
early (suc l) r (fsuc i) = fsuc (early l r i)

late : (l r : Nat) → Fin r → Fin (l + r)
late zero r i = i
late (suc l) r i = fsuc (late l r i)

merge : (Fin l → U) → (Fin r → U) → Fin (l + r) → U
merge {zero} a b = b
merge {suc l} a b fzero = a fzero
merge {suc l} a b (fsuc i) = merge (λ j → a (fsuc j)) b i

first-bank : (a : Fin l → U) (b : Fin r → U) (i : Fin l) →
  merge a b (early l r i) ≡ a i
first-bank {suc l} a b fzero = refl
first-bank {suc l} a b (fsuc i) = first-bank (λ j → a (fsuc j)) b i

second-bank : (a : Fin l → U) (b : Fin r → U) (i : Fin r) →
  merge a b (late l r i) ≡ b i
second-bank {zero} a b i = refl
second-bank {suc l} a b i = second-bank (λ j → a (fsuc j)) b i

unary : U → Body 0
unary star = point
unary z = first
unary (R a b) = rec (unary a) (unary b)

apply-unary : (u : U) → apply (unary u) z star ≡ u
apply-unary star = refl
apply-unary z = refl
apply-unary (R a b) rewrite apply-unary a | apply-unary b = refl

assign : (Fin n → U) → Sub n 0
assign a = images z (λ i → unary (a i))

fields : (w : Word) → len w ≤ k → Fin k → U
fields [] _ _ = star
fields (b ∷ w) (s≤s h) fzero = raw b
fields (b ∷ w) (s≤s h) (fsuc i) = fields w h i

recover : (f : Fin k → Fin n) (a : Fin n → U) (w : Word) (h : len w ≤ k) →
  (∀ i → a (f i) ≡ fields w h i) → scan (assign a) (holes k f) ≡ w
recover {zero} f a [] h e = refl
recover {suc k} f a [] h e
  rewrite apply-unary (a (f fzero)) | e fzero =
    recover (λ i → f (fsuc i)) a [] z≤n (λ i → e (fsuc i))
recover {suc k} f a (b ∷ w) (s≤s h) e
  rewrite apply-unary (a (f fzero)) | e fzero | quote-live b =
    cong (b ∷_) (recover (λ i → f (fsuc i)) a w h (λ i → e (fsuc i)))

prefix : List (Term n) → star {n} ↝ star
prefix [] = cast same
prefix (t ∷ ts) = then-do (prefix ts) (use point t)

suffix : List (Term n) → z {n} ↝ z
suffix [] = cast same
suffix (t ∷ ts) = then-do (suffix ts) (use neutral t)

prefix-calls : (ts : List (Term n)) → calls (prefix ts) ≡ ts
prefix-calls [] = refl
prefix-calls (t ∷ ts) = cong (t ∷_) (prefix-calls ts)

suffix-calls : (ts : List (Term n)) → calls (suffix ts) ≡ ts
suffix-calls [] = refl
suffix-calls (t ∷ ts) = cong (t ∷_) (suffix-calls ts)

module Build (l r : Nat) where
  lefts = holes l (early l r)
  rights = holes r (late l r)

  evaluator : O.Open (l + r)
  evaluator = then-do (prefix lefts) (then-do (use first z) (suffix rights))

  trace-plan : calls evaluator ≡ rights ++ (z ∷ lefts)
  trace-plan rewrite suffix-calls rights | prefix-calls lefts = assoc rights (z ∷ []) lefts

  price : slots evaluator ≡ r + suc l
  price = trans (cong len trace-plan) (trans (lengths rights (z ∷ lefts)) total)
    where
    total : len rights + suc (len lefts) ≡ r + suc l
    total rewrite number r (late l r) | number l (early l r) = refl

  code : {w : Word} → Fits l r w → Fin (l + r) → U
  code (fit a b i j _) = merge (fields a i) (fields b j)

  delivers : {w : Word} (p : Fits l r w) → answer evaluator (assign (code p)) ≈ write w
  delivers (fit a b i j refl) = join (reads evaluator σ) (identical (cong write proof))
    where
    f = fields a i
    g = fields b j
    σ = assign (merge f g)
    proof : scan σ (calls evaluator) ≡ b ++ (eye ∷ a)
    proof rewrite trace-plan | scan-append σ rights (z ∷ lefts)
                | recover (late l r) (merge f g) b j (second-bank f g)
                | recover (early l r) (merge f g) a i (first-bank f g) = refl

  -- After any assignment, the resulting opaque-motive derivation
  -- computes at the point by UseSection.compute, for every method.
  chosen : {w : Word} → Fits l r w → S.Section
  chosen p = reindex (assign (code p)) evaluator

-- A menu can be infinite. The upper bound is constructive given a
-- fitting witness for each entry. No decidability of an infinite menu.
module Menu (I : Set) (w : I → Word) where
  record Realization : Set where
    field
      arity : Nat
      program : O.Open arity
      input : I → Sub arity zero
      fresh : ∀ i → image (input i) ≈ z
      exact-at : ∀ i → answer program (input i) ≈ write (w i)

  record Layout : Set where
    constructor layout
    field
      earlier later : Nat
      within : ∀ i → Fits earlier later (w i)

  extract : Realization → Layout
  extract d = layout (len (pre c)) (len (post c))
    (λ i → necessary-fit program c (input i) (fresh i) (exact-at i))
    where
    open Realization d
    c = required program

  compile : Layout → Realization
  compile (layout l r p) = record
    { arity = l + r ; program = B.evaluator
    ; input = λ i → assign (B.code (p i))
    ; fresh = λ _ → same ; exact-at = λ i → B.delivers (p i) }
    where module B = Build l r

  price : Layout → Nat
  price (layout l r p) = r + suc l

  lower : (d : Realization) → slots (Realization.program d) ≡ price (extract d)
  lower d = cost (Realization.program d) (required (Realization.program d))

  upper : (c : Layout) → slots (Realization.program (compile c)) ≡ price c
  upper (layout l r p) = Build.price l r
