{-# OPTIONS --safe --without-K #-}

module Wall1.GenericRight where

-- Substitution *into* a raw generic response. The tree of the fixed
-- assignment stays on the outside, reversing the order in ForkFactor.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.GenericSubstitutionNaturality
open import Wall1.SpecializeDiamond
open import Wall1.SpecializeMaps using (_≃_)
open import Wall1.SpecializeInspect using (Decision; yes; no)
open import Wall1.ForkTree
open import Wall1.ForkFactor as F using (Slot; P; m; assign; family)
open import Wall1.ForkSyntax using (Live; root; left; right; Track; here; down₁; down₂; module Along)
open import Wall1.ForkKernels using (classify; open-path; ground)
open import Wall1.ForkLift using (to-normal)
import Wall1.ConsumerSyntax as K

private variable
  t s : Tree

Right : Tree → Tree → Set
Right t s = Σ Tree (λ c → (t [ c ]) ≡ s)

unit : (t : Tree) → (t [ hole ]) ≡ t
unit hole = refl
unit point = refl
unit (fork a b) = cong₂ fork (unit a) (unit b)

fill : (t c : Tree) → subst (assign t) (family P c) ≈ family P (t [ c ])
fill t c = via (by-eq (F.change (assign t) P c)) (F.substitute c t P)

supply : (t s : Tree) → Right t s → Σ (KTm Slot) (λ z → subst (assign t) z ≈ family P s)
supply t .(t [ c ]) (c , refl) = family P c , fill t c

private
  pinned : Builds point t → (c : Tree) → (t [ c ]) ≡ t
  pinned copy c = refl
  pinned const c = refl
  pinned (node h k) c = cong₂ fork (pinned h c) (pinned k c)

  distinct : family P t ≈ family P s → t ≡ s
  distinct {t} {s} h = faithful t s (arg (unique (F.clean P t) (F.clean P s) h))
    where
    arg : ∀ {a b : KTm (Lift Slot)} →
          k-lam k-unit-ty (k-app (k-var (free P)) a) ≡ k-lam k-unit-ty (k-app (k-var (free P)) b) →
          a ≡ b
    arg refl = refl

  -- A ground outer tree fixes the composite assignment, and sends
  -- every family in the test language to that one tree.
  fixed : Builds point t → (s : Tree) → (z : KTm Slot) →
          subst (assign t) z ≈ family P s → Right t s
  fixed {t} h s z e = s , distinct (via (back (fill t s))
    (via (move (assign t) (back e)) (via (F.carry t t (assign t) keep z) e)))
    where
    keep : (assign t ∘s assign t) ≃ assign t
    keep P = via (fill t t) (by-eq (cong (family P) (pinned h t)))
    keep m = same

  -- Any selected occurrence of the hole leads to an actual subtree
  -- of the final argument. A path entering a leaf has no witness.
  subtree : {d : Live t} (s : Tree) {x : KTm (Lift Slot)} →
            Track d (pat s) x → Σ Tree (λ c → x ≡ pat c)
  subtree hole here = hole , refl
  subtree point here = point , refl
  subtree (fork a b) here = fork a b , refl
  subtree (fork a b) (down₁ h) = subtree a h
  subtree (fork a b) (down₂ h) = subtree b h

module Path {t : Tree} (d : Live t) where
  module R = Along d

  private
    pure-tree : (c : Tree) → R.Reads (free P) (pat c) (pat c)
    pure-tree hole = R.v (λ ())
    pure-tree point = R.base
    pure-tree (fork a b) = R.ap (R.ap (R.ap R.g (R.fn R.unit R.unit)) (pure-tree a)) (pure-tree b)

    read-family : (s : Tree) {y : KTm Slot} →
                  R.Reads P (family P s) y → Σ Tree (λ c → y ≡ family P c)
    read-family s (R.fn R.unit (R.ap (R.v f) _)) with f refl
    ... | ()
    read-family s (R.fn R.unit (R.use _ h r)) with subtree s h
    ... | c , refl = c , cong (λ u → k-lam k-unit-ty (k-app (k-var (free P)) u))
                               (R.single r (pure-tree c))

    after-hole : (assign t ∘s assign hole) ≃ assign t
    after-hole P = via (fill t hole) (by-eq (cong (family P) (unit t)))
    after-hole m = same

  -- The generic program need not itself be normalizing. Its image
  -- along the one-hole wrapper has a reduct of exactly the right form.
  trace : (s : Tree) (z : KTm Slot) → subst (assign t) z ≈ family P s →
          Σ Tree (λ c → subst (assign hole) z ↠ family P c)
  trace s z h with R.through (R.initial z) (to-normal (F.clean P s) h)
  ... | y , r , k with read-family s r
  ... | c , refl = c , k

  factor : (s : Tree) (z : KTm Slot) → subst (assign t) z ≈ family P s → Right t s
  factor s z e with trace s z e
  ... | c , h = c , distinct (via (back (fill t c))
    (via (move (assign t) (back (forward h))) (via (F.carry hole t (assign t) after-hole z) e)))

required : (t s : Tree) (z : KTm Slot) → subst (assign t) z ≈ family P s → Right t s
required t s z h with classify t
... | ground g = fixed g s z h
... | open-path d = Path.factor d s z h

-- A live tree forces the filler by one path, even if that path
-- occurs repeatedly. The final equality checks every other branch.
select : Live t → Tree → Tree
select root s = s
select (left d) (fork a b) = select d a
select (right d) (fork a b) = select d b
select (left _) hole = hole
select (left _) point = hole
select (right _) hole = hole
select (right _) point = hole

selected : (d : Live t) (c : Tree) → select d (t [ c ]) ≡ c
selected root c = refl
selected (left d) c = selected d c
selected (right d) c = selected d c

unique-filler : (d : Live t) → ∀ {a b} → (t [ a ]) ≡ (t [ b ]) → a ≡ b
unique-filler d {a} {b} e = trans (sym (selected d a)) (trans (cong (select d) e) (selected d b))

right? : (t s : Tree) → Decision (Right t s)
right? t s with classify t
... | ground g with equal t s
...   | yes e = yes (hole , trans (unit t) e)
...   | no f = no (λ { (c , e) → f (trans (sym (pinned g c)) e) })
right? t s | open-path d with equal (t [ select d s ]) s
... | yes e = yes (select d s , e)
... | no f = no (λ { (c , e) → f (trans
  (cong (λ z → t [ z ]) (trans (cong (select d) (sym e)) (selected d c))) e) })

-- Neither order of the two tree substitutions implies the other.
module Examples where
  stem duplicate : Tree
  stem = fork point hole
  duplicate = fork hole hole

  right-only : Right stem (stem [ duplicate ])
  right-only = duplicate , refl

  no-post : F.Factor stem (stem [ duplicate ]) → K.Empty
  no-post f = impossible (F.invert f)
    where
    impossible : Builds stem (stem [ duplicate ]) → K.Empty
    impossible (node _ (node () _))

  post-only : F.Factor stem (duplicate [ stem ])
  post-only = F.construct (node copy copy)

  no-right : Right stem (duplicate [ stem ]) → K.Empty
  no-right (c , ())

  -- The same index at the method does not supply either kind of
  -- extension, in either direction.
  reverse : Tree
  reverse = fork hole point

  same-point : (stem [ point ]) ≡ (reverse [ point ])
  same-point = refl

  same-domain : k-app (family P stem) k-unit ≈ k-app (family P reverse) k-unit
  same-domain = via (G.apply-family P stem k-unit) (back (G.apply-family P reverse k-unit))
    where import Wall1.GenericCallPaths as G

  no-forward-post : F.Factor stem reverse → K.Empty
  no-forward-post f = impossible (F.invert f)
    where
    impossible : Builds stem reverse → K.Empty
    impossible (node () _)

  no-backward-post : F.Factor reverse stem → K.Empty
  no-backward-post f = impossible (F.invert f)
    where
    impossible : Builds reverse stem → K.Empty
    impossible (node _ ())

  no-forward-right : Right stem reverse → K.Empty
  no-forward-right (c , ())

  no-backward-right : Right reverse stem → K.Empty
  no-backward-right (c , ())
