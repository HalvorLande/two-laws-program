{-# OPTIONS --safe --without-K #-}

-- An additional client permission: rebind the fixed neutral z of a
-- query while keeping its unknown input slot free. Ordinary substitution
-- moves BOTH the input and reference. It supplies the diagonal facts
-- used below, but does not by itself grant crossed queries.
module Wall1.ReboundCheck where

open import Agda.Builtin.Equality using (_≡_)
open import Agda.Builtin.Nat using (zero)
open import LawV2.SelfContainmentGenerativity using
  (Fin; fzero; fsuc; inl; inr; ¬_; ⊥; ⊥-elim)
open import Wall1.OpenNormalization
open import Wall1.TerminalRecovery using (U; _[_]; congruent; plug; cancel; collapse)
open import Wall1.UnitFactors using (conservative)
open import Wall1.MixedQuery using (dichotomy)
open import Wall1.AdaptiveChecks using (Hit; Live; tag; live-tag; distinct-tag)
open import Wall1.TiedEvidence using (inspect)
open import Wall1.DirectedEvidence using (_↝_)
import Wall1.FixedIndices as F

private
  variable
    v w : U

  assign : U → Sub zero zero
  assign t = images t (λ ())

rebind : U → Body zero → Body zero
rebind t A = replace (assign t) A

Check : Body zero → Body zero → U → U → Set
Check A B t v = Hit (rebind t A) (rebind t B) v

change : ∀ A B t → v ≈ w → Check A B t v → Check A B t w
change A B t e h = join (back (respects (rebind t A) e same))
                        (join h (respects (rebind t B) e same))

-- Moving the input together with the reference preserves all hits.
-- At a live new reference it preserves all misses as well.
move : ∀ A B p t → Hit A B p → Check A B t (p [ t ])
move A B p t h = join (back (identical (applied (assign t) A p star)))
  (join (along (assign t) h) (identical (applied (assign t) B p star)))

reflect : ∀ A B p t → Live t → Check A B t (p [ t ]) → Hit A B p
reflect A B p t live h = conservative (apply A p star) (apply B p star) t live
  (join (identical (applied (assign t) A p star))
    (join h (back (identical (applied (assign t) B p star)))))

survive : ∀ p t → Live p → Live t → Live (p [ t ])
survive p t lp lt e = lp (conservative p star t lt e)

-- A one-sided trace inclusion suffices on live inputs. For an input
-- convertible to the point its answers are constant on live references,
-- so equality of traces also distinguishes that exceptional class.
Included : (U → U → Set) → U → U → Set
Included test v w = ∀ t → Live t → test t v → test t w

module Witness (A B : Body zero) (p q : U)
               (lp : Live p) (yes : Hit A B p) (no : ¬ Hit A B q) where

  -- q need not even be live. Its failure excludes the universal
  -- branch after every live reassignment of the reference.
  isolates : ∀ t v → Live t → Live v → Check A B t v → v ≈ p [ t ]
  isolates t v lt lv h with dichotomy (rebind t A) (rebind t B)
  ... | inl universal = ⊥-elim (no (reflect A B q t lt (universal (q [ t ]))))
  ... | inr one = one v (p [ t ]) lv (survive p t lp lt) h (move A B p t yes)

  accepts : ∀ t v → v ≈ p [ t ] → Check A B t v
  accepts t v e = change A B t (back e) (move A B p t yes)

  test : U → U → Set
  test t v = Check A B t (p [ v ])

  diagonal : ∀ t → test t t
  diagonal t = move A B p t yes

  detect : ∀ t v → Live t → Live v → test t v → v ≈ t
  detect t v lt lv h = cancel p lp v t (isolates t (p [ v ]) lt (survive p v lp lv) h)

  live-separation : ∀ v w → Live v → Live w → Included test v w → v ≈ w
  live-separation v w lv lw incl = back (detect v w lv lw (incl v lv (diagonal v)))

  -- A concrete identity matrix of arbitrary finite order.
  matrix : ∀ n (i j : Fin n) → test (tag i) (tag j) → i ≡ j
  matrix n i j h = distinct-tag i j (back (detect (tag i) (tag j) (live-tag i) (live-tag j) h))

  private
    point-vs-live : ∀ v w → v ≈ star → Live w → Included test v w → Included test w v → ⊥
    point-vs-live v w e lw f g = absurd (join (back (all z (live-tag {1} fzero)))
      (all (R star z) (live-tag {2} (fsuc fzero))))
      where
      positive : Hit A B star
      positive = reflect A B star w lw (change A B w (collapse p e) (g w lw (diagonal w)))

      all : ∀ t → Live t → w ≈ t
      all t lt = detect t w lt lw
        (f t lt (change A B t (back (collapse p e)) (move A B star t positive)))

      absurd : ¬ (z {zero} ≈ R star z)
      absurd h with sound h
      ... | ()

  separation : ∀ v w → Included test v w → Included test w v → v ≈ w
  separation v w f g with inspect v | inspect w
  ... | inl e | inl d = join e (back d)
  ... | inl e | inr lw = ⊥-elim (point-vs-live v w e lw f g)
  ... | inr lv | inl d = ⊥-elim (point-vs-live w v d lv g f)
  ... | inr lv | inr lw = live-separation v w lv lw f

-- In particular a hit at z and miss at L(z) suffice to recognize
-- every live input by testing directly against its own reference.
L : U → U
L v = R star v

z-live : Live z
z-live = live-tag {1} fzero

different : ¬ (L z ≈ z)
different h with sound h
... | ()

module Bare (A B : Body zero) (yes : Hit A B z) (no : ¬ Hit A B (L z)) =
  Witness A B z (L z) z-live yes no

-- FixedIndices supplies H(v) at the same ordered pair of endpoint
-- indices for every v. The permission concerns a separate reference
-- in a client, never an extra substitution inside that program.
module Program (h : F.x ↝ F.y) where
  H : U → U
  H = F.response h

  private
    unit : ∀ p → p [ z ] ≈ p
    unit star = same
    unit z = same
    unit (R a b) = under (unit a) (unit b)

    at-z : H z ≈ F.pattern-of h
    at-z = join (identical (F.instantiate h z)) (unit (F.pattern-of h))

    live : Live (H z)
    live e = F.active h (join (back at-z) e)

    action : ∀ v → H v ≈ H z [ v ]
    action v = join (identical (F.instantiate h v)) (back (congruent at-z v))

  module Client (A B : Body zero) (yes : Hit A B (H z)) (no : ¬ Hit A B (H (L z))) where
    private
      module W = Witness A B (H z) (H (L z)) live yes no

    read : U → U → Set
    read t v = Check A B t (H v)

    positive : ∀ t v → v ≈ t → read t v
    positive t v e = W.accepts t (H v) (join (action v) (plug (H z) e))

    detect : ∀ t v → Live t → Live v → read t v → v ≈ t
    detect t v lt lv h′ = W.detect t v lt lv (change A B t (action v) h′)

    live-separation : ∀ v w → Live v → Live w → Included read v w → v ≈ w
    live-separation v w lv lw f = back (detect v w lv lw (f v lv (positive v v same)))

    private
      translate : ∀ v w → Included read v w → Included W.test v w
      translate v w f t lt e = change A B t (action w)
        (f t lt (change A B t (back (action v)) e))

    separation : ∀ v w → Included read v w → Included read w v → v ≈ w
    separation v w f g = W.separation v w (translate v w f) (translate w v g)

  -- One concrete comparison: R(unknown,*) against a preselected H(z).
  -- This instantiates the hypothesis. It does not license the reader.
  lhs rhs : Body zero
  lhs = rec first point
  rhs = embed (H z)

  yes : Hit lhs rhs (H z)
  yes = join (beta _) (back (identical (embedded (H z) (H z) star)))

  no : ¬ Hit lhs rhs (H (L z))
  no e = different (F.reflects h (L z) z
    (join (back (beta _)) (join e (identical (embedded (H z) (H (L z)) star)))))

  module Example = Client lhs rhs yes no
