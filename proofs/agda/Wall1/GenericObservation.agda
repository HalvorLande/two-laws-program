{-# OPTIONS --safe --without-K #-}

module Wall1.GenericObservation where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.GenericSubstitutionNaturality
open import Wall1.SpecializeDiamond hiding (first; second)
import Wall1.ConsumerSyntax as K
import Wall1.CompositionSyntax as C
import Wall1.SpecializeInert as I
open import Wall1.ForkTree
open import Wall1.ForkFactor using (family; action)
open import Wall1.ForkSyntax using (Live; root)
open import Wall1.ForkKernels using (classify; open-path; ground)
open import Wall1.GenericCallPaths using (Target; p₀; same-tree; same-type; apply-family)
open import Wall1.GenericImage using (fixed; Possible; live; equal-trees)
open import Wall1.GenericHidden using (input; module Stock)
open import Wall1.GenericFixed using (Same)
open import Wall1.GenericTemplate as T using (form; Shared)
open import Wall1.GenericAnchor using (module Reader)
open import Wall1.SpecializeMaps using (Image; image; nf; correct)

private variable
  V : Set
  t s : Tree

-- Uniform in the ambient context. The inputs are the normal method
-- domain and result type, in that order. There is no route, family,
-- argument, method value or reduction proof among the reader's inputs.
record Solution (t s : Tree) : Set₁ where
  field
    read : ∀ {V} → KTm V → KTm V → KTm V
    works : ∀ {V} (g a : KTm V)
            (i : Image (form t g k-unit)) (j : Image (form t g a)) →
            read (nf i) (nf j) ≈ form s g a

-- The staged call and the formula used above give the same query.
staged : (t : Tree) (g x : KTm V) → k-app (action t g) x ≈ form t g x
staged t g x = via (forward (step (beta (stay _) (stay x)) stop))
  (by-eq (cong₂ k-app (C.drop x g) (subst-eval (C.one x) t (k-var bound))))

module Lower (t s : Tree) (r : Solution t s) where
  private
    value : ∀ w g a → Image (form w (family p₀ g) (pat a))
    value w g a = image (Stock.show (input w g a)) (Stock.clean _)
      (via (back (staged w (family p₀ g) (pat a))) (Stock.displays w g a))

    reply : ∀ g a → Solution.read r (Stock.show (input t g point)) (Stock.show (input t g a)) ≈
                    Stock.show (input s g a)
    reply g a = via (Solution.works r (family p₀ g) (pat a) (value t g point) (value t g a))
                    (correct (value s g a))

    test : ∀ g a h b → input t g point ≡ input t h point → input t g a ≡ input t h b →
           input s g a ≡ input s h b
    test g a h b e f = same-tree _ _ (via (same-type (input s g a))
      (via (back (reply g a))
        (via (by-eq (cong₂ (Solution.read r) (cong Stock.show e) (cong Stock.show f)))
             (reply h b))))

    at-point : ∀ t b → ((t [ point ]) [ b ]) ≡ (t [ point ])
    at-point hole b = refl
    at-point point b = refl
    at-point (fork a c) b = cong₂ fork (at-point a b) (at-point c b)

  -- At argument point the two observations coincide. The hidden
  -- family may be either the generic family or constant at that value.
  same-point : Same t s
  same-point = trans (sym (at-point t (s [ point ])))
    (test (t [ point ]) point hole point (at-point t _) (at-point t _))

  -- If t is ground, holding the family fixed and varying only the
  -- argument already forces the entire index s to equal t.
  rigid : Builds point t → t ≡ s
  rigid h = trans (sym (fixed h point)) (trans same-point
    (trans (test hole point hole hole refl (trans (fixed h point) (sym (fixed h hole))))
           (unit s)))
    where open import Wall1.GenericRight using (unit)

  required : Possible t s
  required with classify t
  ... | open-path d = live d
  ... | ground h = equal-trees (rigid h)

from-template : (p : Live t) → Same t s → ∀ {g a y z : KTm V} → Shared t g a y z →
                Reader.read p s y z ≈ form s g a
from-template {s = s} p eq h =
  via (by-eq (trans (cong₂ (Reader.read p s) (sym first) (sym second))
                    (Reader.correct p s eq body arg))) (replay s)
  where open Shared h
-- Together with Lower.same-point and Lower.required this is exact.
unchanged : Solution t t
unchanged = record { read = λ y z → z ; works = λ g a i j → back (correct j) }

suffices : Same t s → Possible t s → Solution t s
suffices eq (equal-trees refl) = unchanged
suffices {t = hole} {s = hole} eq (live _) = unchanged
suffices {t = hole} {s = point} eq (live _) =
  record { read = λ y z → y ; works = λ g a i j → back (correct i) }
suffices {t = hole} {s = fork _ _} () (live _)
suffices {t = point} eq (live ())
suffices {t = fork l r} {s} eq (live p) = record
  { read = Reader.read p s
  ; works = λ g a i j → from-template {s = s} p eq (T.forked l r g a i j) }
