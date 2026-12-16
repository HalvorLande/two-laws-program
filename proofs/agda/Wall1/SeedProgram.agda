{-# OPTIONS --safe --without-K #-}

-- Every possible direct transfer after erasure has an implementation
-- using just S(*,*) as scrutinee, possibly many times. No depth bound.
module Wall1.SeedProgram where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import LawV2.SelfContainmentGenerativity using (fzero; sym; trans; cong)
open import Wall1.OpenNormalization
open import Wall1.DirectedEvidence
open import Wall1.ObservedProgram using (run; naturality; actual)
open import Wall1.PointObservation using (reply)
open import Wall1.TiedEvidence using (Move; u)
import Wall1.ContextualReceipt as C
open C.Verification using (forget)

private
  variable
    a b c x y : Term 1
    i j n : Nat

steps : Nat → Term n → Term n → Term n
steps zero w d = d
steps (suc i) w d = R (steps i w d) w

respects-input : ∀ {w v d e : Term n} i → w ≈ v → d ≈ e → steps i w d ≈ steps i v e
respects-input zero h e = e
respects-input (suc i) h e = under (respects-input i h e) h

private
  append : ∀ i j d → steps i u (steps j u d) ≡ steps (i + j) u d
  append zero j d = refl
  append (suc i) j d rewrite append i j d = refl

  changed : (l : a ≡ x) (r : b ≡ y) (h : a ↝ b) (d : Term 1) → run (change l r h) d ≡ run h d
  changed refl refl h d = refl

  lift-run : ∀ (A : Body 1) (h : a ↝ b) (d : Term 1) → run (through A h) d ≡ run h d
  lift-run A (cast _) d = refl
  lift-run A (use B t) d = changed (filled A B point star star)
     (filled A B point t star) (use (fill A B point) t) d
  lift-run A (then-do g h) d rewrite lift-run A g d | lift-run A h (run g d) = refl

record Plan (a b : Term 1) : Set where
  constructor plan
  field
    proof : a ↝ b
    calls : Nat
    form : ∀ d → run proof d ≡ steps calls u d
open Plan public

private
  trivial : a ≈ b → Plan a b
  trivial e = plan (cast e) 0 (λ _ → refl)

  adjust : a ≡ x → b ≡ y → Plan a b → Plan x y
  adjust refl refl h = h

  seq : Plan a b → Plan b c → Plan a c
  seq (plan h i e) (plan g j f) = plan (then-do h g) (j + i)
    (λ d → trans (f (run h d)) (trans (cong (steps j u) (e d)) (append j i d)))

  lift : ∀ A → Plan a b → Plan (at A a) (at A b)
  lift A (plan h i f) = plan (through A h) i (λ d → trans (lift-run A h d) (f d))

  grow : (op : Term 1 → Term 1 → Term 1) (node : Body 1 → Body 1 → Body 1) →
         (∀ A B t → at (node A B) t ≡ op (at A t) (at B t)) →
         Plan star a → Plan star b → Plan (op star star) (op a b)
  grow {a} {b} op node eq h k = seq
    (adjust (eq first point star) (eq first point a) (lift (node first point) h))
    (adjust (second′ star) (second′ b) (lift (node (embed a) first) k))
    where
    second′ : ∀ t → at (node (embed a) first) t ≡ op a t
    second′ t = trans (eq (embed a) first t) (cong (λ q → op q t) (embedded a t star))

-- Build a subtree from the point. An R node can start at R(*,*).
-- At S the only primitive step is * to S(*,*). Then fill both slots.
birth : ∀ a → Plan star (sub forget a)
birth star = trivial same
birth z = trivial same
birth (R a b) = seq (trivial (back (beta star)))
  (grow R rec (λ _ _ _ → refl) (birth a) (birth b))
birth (ask fzero a b) = seq (plan (forward u) 1 (λ _ → refl))
  (grow (ask fzero) (call fzero) (λ _ _ _ → refl) (birth a) (birth b))

refine : a ↝ b → Plan (sub forget a) (sub forget b)
refine (cast h) = trivial (along forget h)
refine (use A t) = adjust (sym (applied forget A star star)) (sym (applied forget A t star))
  (lift (replace forget A) (birth t))
refine (then-do g h) = seq (refine g) (refine h)

private
  twice : ∀ t → sub forget (sub forget t) ≡ sub forget t
  twice star = refl
  twice z = refl
  twice (R a b) rewrite twice a | twice b = refl
  twice (ask fzero a b) rewrite twice a | twice b = refl

choose : ∀ x y → Move x y → Plan (sub forget x) (sub forget y)
choose x y h = adjust (twice x) (twice y) (refine h)

private
  subst-steps : ∀ (σ : Sub 1 zero) i →
                sub σ (steps i u star) ≡ steps i (sub σ u) star
  subst-steps σ zero = refl
  subst-steps σ (suc i) rewrite subst-steps σ i = refl

result : (P : Plan a b) (σ : Sub 1 zero) →
         reply (reindex σ (proof P)) ≡ steps (calls P) (sub σ u) star
result (plan h n law) σ = trans (actual (reindex σ h)) (trans (naturality σ h star)
  (trans (cong (sub σ) (law star)) (subst-steps σ n)))
