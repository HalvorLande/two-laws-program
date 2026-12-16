{-# OPTIONS --safe --without-K #-}

-- Exact opaque-motive observation. Keep the division between the two
-- lists. Erasing the division is in general a proper quotient.
module Wall1.BranchMarked where

open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst)
open import Agda.Builtin.Unit using (tt)
open import LawV2.SelfContainmentGenerativity using (trans; sym; cong; _≤_; ≤-refl; s≤s; z≤n)
open import Wall1.BranchMotive
open import Wall1.BranchFlow
open import Wall1.BranchWords using (Word; add; scan; thin; write)
open import Wall1.BranchPivot
open import Wall1.OpenNormalization hiding (necessary; sufficient; stable)
open import Wall1.DirectedEvidence using (reindex)
open import Wall1.UnitFactors using (raw; read; form; up; pt; eye; quote-live; reduce)
import Wall1.PointSyntax as P
import Wall1.SuffixSyntax as D
import Wall1.TerminalEvidence as E
import Wall1.PointObservation as Q
import Wall1.OpenSection as O
import Wall1.BranchPlan as B

private variable n l r : Nat

record Marked : Set where
  constructor mark
  field
    before after : Word
open Marked public

show : Marked → Out
show (mark a b) = normal a b

-- This decoder is total on raw expressions. Its correctness on direct
-- answers suffices. An arbitrary expression need not encode a section.
read-step : M → T → Marked → Marked
read-step P.pt t (mark a b) = mark (add (form (E.term t)) a) b
read-step (P.v D.here) t p = p
read-step (P.v (D.old _)) t (mark a b) = mark a (add (form (E.term t)) b)
read-step (P.rec _ _) t p = p

decode : Out → Marked
decode (D.arg _) = mark [] []
decode (D.call A e t) = read-step (P.nf A) (P.nf t) (decode e)

remove : ∀ A p → read-step A P.pt p ≡ p
remove P.pt (mark _ _) = refl
remove (P.v D.here) p = refl
remove (P.v (D.old _)) (mark _ _) = refl
remove (P.rec _ _) p = refl

stable : {a b : Out} → a D.≃ b → decode a ≡ decode b
stable D.rid = refl
stable (D.rev h) = sym (stable h)
stable (D.via i j) = trans (stable i) (stable j)
stable (D.inside i h j) rewrite P.sound i | stable h | P.sound j = refl
stable (D.compute {A} {b}) = remove (P.nf A) (decode b)

private
  read-live : ∀ b → form (E.term (P.nf (E.index (raw b)))) ≡ up b
  read-live b = trans (Wall1.UnitFactors.canonical
    (back (E.reflect (P.normalize (E.index (raw b))))))
    (trans (cong form (E.back-index (raw b))) (quote-live b))

  left : ∀ a → decode (layer false a seed) ≡ mark a []
  left [] = refl
  left (b ∷ a) rewrite left a | read-live b = refl

  right : ∀ a b → decode (normal a b) ≡ mark a b
  right a [] = left a
  right a (b ∷ w) rewrite right a w | read-live b = refl

read-show : ∀ p → decode (show p) ≡ p
read-show (mark a b) = right a b

unique : ∀ {p q} → show p D.≃ show q → p ≡ q
unique {p} {q} h = trans (sym (read-show p)) (trans (stable h) (read-show q))

erase : Marked → Word
erase (mark a b) = b ++ (eye ∷ a)

-- Literal equality after specialization of the normal answer.
erased : ∀ p → Q.observe (show p) ≡ write (erase p)
erased (mark a b) = right-eq a b
  where
  left-eq : ∀ a → Q.observe (layer false a seed) ≡ write a
  left-eq [] = refl
  left-eq (b ∷ a) rewrite left-eq a | E.back-index (raw b) = refl
  right-eq : ∀ a b → Q.observe (normal a b) ≡ write (b ++ (eye ∷ a))
  right-eq a [] rewrite left-eq a = refl
  right-eq a (b ∷ w) rewrite right-eq a w | E.back-index (raw b) = refl

out : (h : O.Open n) → Sub n 0 → Out
out h σ = fst (E.build (reindex σ h))

cast-out : ∀ {e f : Out} → e ≡ f → e D.≃ f
cast-out refl = D.rid

-- A single pair of lists of slots for all choices, with an exact
-- representation theorem for every specialized opaque answer.
record Format (h : O.Open n) : Set where
  constructor format
  field
    earlier later : List (Term n)
    count-all : slots h ≡ len later + suc (len earlier)
    agrees : (σ : Sub n 0) → image σ ≈ z →
      out h σ D.≃ normal (scan σ earlier) (scan σ later)
open Format public

split : (h : O.Open n) → Format h
split h with classify h
... | explain (cross a b) q p = format a b q
  (λ σ v → D.via (cast-out (real h σ)) (p σ v D.rid))

complete-at : (h : O.Open n) (σ : Sub n 0) → image σ ≈ z →
              out h σ D.≃ show (decode (out h σ))
complete-at h σ v with agrees (split h) σ v
... | e = D.via e (cast-out (cong show (sym (trans (stable e)
    (read-show (mark (scan σ (earlier (split h))) (scan σ (later (split h)))))))))

record Room (l r : Nat) (w : Marked) : Set where
  constructor room
  field
    enough-before : len (before w) ≤ l
    enough-after : len (after w) ≤ r
open Room public

necessary : (h : O.Open n) (σ : Sub n 0) → image σ ≈ z →
            ∀ {w} → out h σ D.≃ show w →
            Room (len (earlier (split h))) (len (later (split h))) w
necessary h σ v {w} e with unique
  {p = w} {q = mark (scan σ (earlier (split h))) (scan σ (later (split h)))}
  (D.via (D.rev e) (agrees (split h) σ v))
... | refl = room (thin σ (earlier (split h))) (thin σ (later (split h)))

-- A concrete realization for lists of arbitrary Unit scrutinees.
layout : (a b : List (Term n)) → O.Open n
layout a b = A.then-do (B.prefix a) (A.then-do (A.use first z) (B.suffix b))
  where module A = Wall1.DirectedEvidence

width : (a b : List (Term n)) → slots (layout a b) ≡ len b + suc (len a)
width a b rewrite B.prefix-calls a | B.suffix-calls b | assoc b (z ∷ []) a =
  lengths b (z ∷ a)

private
  one : ∀ s (t : Term 0) w {e f} → e D.≃ layer s w f →
    D.call (at s) e (E.index t) D.≃ layer s (add (form t) w) f
  one s t w h with form t | reduce t
  ... | pt | q = D.via (D.inside P.same h (E.preserve q)) D.compute
  ... | up a | q = D.inside P.same h (E.preserve q)

  head-eq : (a : List (Term n)) (σ : Sub n 0) →
    act (B.prefix a) σ seed D.≃ layer false (scan σ a) seed
  head-eq [] σ = D.rid
  head-eq (t ∷ a) σ = one false (sub σ t) (scan σ a) (head-eq a σ)

  tail-eq : (b : List (Term n)) (σ : Sub n 0) → image σ ≡ z → {e f : Out} → e D.≃ f →
    act (B.suffix b) σ e D.≃ layer true (scan σ b) f
  tail-eq [] σ p e = e
  tail-eq (t ∷ b) σ@(images .z _) refl e = one true (sub σ t) (scan σ b) (tail-eq b σ refl e)

delivers : (a b : List (Term n)) (σ : Sub n 0) → image σ ≡ z →
  out (layout a b) σ D.≃ normal (scan σ a) (scan σ b)
delivers a b σ p = D.via (cast-out (real (layout a b) σ))
  (tail-eq b σ p (D.inside P.same (head-eq a σ) (E.preserve (identical p))))

-- Connect the classifier to the original section itself, even if no
-- late substitution is being requested.
private
  unchanged-body : (B : Body 0) → replace identity B ≡ B
  unchanged-body point = refl
  unchanged-body first = refl
  unchanged-body second = refl
  unchanged-body neutral = refl
  unchanged-body (rec a b) rewrite unchanged-body a | unchanged-body b = refl

  original : ∀ {x y : Term 0} (h : x Wall1.DirectedEvidence.↝ y)
    (δ : Agda.Builtin.Unit.⊤ → T) (u : E.From.Out δ x) →
    act h identity (fst u) ≡ fst (E.From.extend δ h u)
  original (Wall1.DirectedEvidence.cast _) δ u = refl
  original (Wall1.DirectedEvidence.use A t) δ u rewrite unchanged-body A | unchanged t = refl
  original (Wall1.DirectedEvidence.then-do h k) δ u rewrite original h δ u =
    original k δ (E.From.extend δ h u)

record-of : O.Open 0 → Marked
record-of h = decode (fst (E.build h))

classifies : (h : O.Open 0) → fst (E.build h) D.≃ show (record-of h)
classifies h = move (trans (real h identity) (original h (λ _ → P.pt) (seed , D.input tt)))
  (complete-at h identity same)
  where
  move : ∀ {e f} → e ≡ f → e D.≃ show (decode e) → f D.≃ show (decode f)
  move refl p = p

class-eq : ∀ h g → record-of h ≡ record-of g → fst (E.build h) D.≃ fst (E.build g)
class-eq h g q = D.via (classifies h) (D.via (cast-out (cong show q)) (D.rev (classifies g)))

specialized : ∀ h → Q.reply h ≈ write (erase (record-of h))
specialized h = join (E.reflect (D.forget-eq (λ _ → P.pt) (classifies h)))
                     (identical (erased (record-of h)))

-- Both directions of the quotient in one concrete example. The generic
-- expression retains the marked position, even when the two letters agree.
swap-example : ∀ {a b} → show (mark [] (a ∷ [])) D.≃ show (mark (b ∷ []) []) →
               LawV2.SelfContainmentGenerativity.⊥
swap-example {a} {b} p with unique {p = mark [] (a ∷ [])} {q = mark (b ∷ []) []} p
... | ()
