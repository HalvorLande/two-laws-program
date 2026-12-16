{-# OPTIONS --safe --without-K #-}

-- Which normalized unary trees can an open transfer actually return?
-- The left spine starts at the point and one right branch on that
-- spine is exactly the variable. Both conditions are necessary.
module Wall1.ReplyGrammar where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import LawV2.SelfContainmentGenerativity using
  (inl; inr; ⊥-elim; trans; sym; cong)
open import Wall1.OpenNormalization
open import Wall1.DirectedEvidence using (_↝_; cast; use; then-do)
open import Wall1.ObservedProgram using (run)
open import Wall1.FixedCall using (Used; required)
open import Wall1.UnitFactors
import Wall1.FixedIndices as F

data Based : Form → Set where
  begin : Based pt
  push : ∀ {a} b → Based a → Based (combine a (up b))

data Ready : Form → Set where
  hit : ∀ {a} → Based a → Ready (combine a (up eye))
  more : ∀ {a} b → Ready a → Ready (combine a (up b))

private
  variable
    a b : Term 2

  append : ∀ {x} y → Based x → Based (combine x y)
  append pt p = p
  append (up b) p = push b p

  later : ∀ {x} y → Ready x → Ready (combine x y)
  later pt p = p
  later (up b) p = more b p

  view : Term 2 → Form
  view t = form (sub F.test t)

  all : (h : a ↝ b) → ∀ d → Based (view d) → Based (view (run h d))
  all (cast _) d p = p
  all (use _ t) d p = append (view t) p
  all (then-do h k) d p = all k (run h d) (all h d p)

  stays : (h : a ↝ b) → ∀ d → Ready (view d) → Ready (view (run h d))
  stays (cast _) d p = p
  stays (use _ t) d p = later (view t) p
  stays (then-do h k) d p = stays k (run h d) (stays h d p)

  seen : (h : a ↝ b) → Used h → ∀ d → Based (view d) → Ready (view (run h d))
  seen (cast _) ()
  seen (use _ t) e d p rewrite canonical (along F.test e) = hit p
  seen (then-do h k) (inl u) d p = stays k (run h d) (seen h u d p)
  seen (then-do h k) (inr u) d p = seen k u (run h d) (all h d p)

forced : (h : F.x ↝ F.y) → Ready (form (F.pattern-of h))
forced h = seen h (required h) star begin

-- For every other branch, a call whose motive is constant at the
-- current index adds exactly that entry without moving the index.
private
  write : Live → Term 2
  write eye = F.u
  write (pad b) = R star (write b)
  write (fork a b) = R (write a) (write b)

  law : ∀ t → view (write t) ≡ up t
  law eye = refl
  law (pad b) rewrite law b = refl
  law (fork a b) rewrite law a | law b = refl

  at-x : ∀ {x} → Based x → Σ (F.x ↝ F.x) λ h → form (F.pattern-of h) ≡ x
  at-x begin = cast same , refl
  at-x (push b p) with at-x p
  ... | h , e rewrite sym e = then-do h (use (call F.T point point) (write b)) ,
    cong (combine (form (F.pattern-of h))) (law b)

  fixed-y : Body 2
  fixed-y = call F.T (call F.S point point) (call F.S point point)

realize : ∀ {x} → Ready x → Σ (F.x ↝ F.y) λ h → form (F.pattern-of h) ≡ x
realize (hit p) with at-x p
... | h , e = then-do h F.example , cong (λ a → combine a (up eye)) e
realize (more b p) with realize p
... | h , e rewrite sym e = then-do h (use fixed-y (write b)) ,
  cong (combine (form (F.pattern-of h))) (law b)
