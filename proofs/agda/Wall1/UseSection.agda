{-# OPTIONS --safe --without-K #-}

-- Direct sections derived once Unit elimination is available. The
-- opaque family Q and d : Q(*) are arbitrary, and z is the section
-- argument. No primitive section is synthesized in the empty basis.
module Wall1.UseSection where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero)
open import Agda.Builtin.Sigma using (Σ; _,_; fst)
open import Agda.Builtin.Unit using (tt)
open import LawV2.SelfContainmentGenerativity using (sym; trans; cong)
open import Wall1.OpenNormalization
open import Wall1.OpenNormalization public using (close)
open import Wall1.DirectedEvidence using (_↝_; cast; use; then-do; change; through; reindex)
open import Wall1.ObservedProgram using (run; actual; naturality)
open import Wall1.PointObservation using (detect)
open import Wall1.TerminalRecovery using (collapse)
open import Wall1.UnitFactors using (form; combine; up; eye; raw; quote-live)
open import Wall1.ReplyGrammar using (Based; begin; push; Ready; hit; more)
import Wall1.ReplyGrammar as G
import Wall1.FixedIndices as F
import Wall1.TerminalEvidence as E
import Wall1.SuffixSyntax as D

Section : Set
Section = star {zero} ↝ z

private
  variable
    n : Nat
    a b c d : Term n

  changed : (e : a ≡ c) (f : b ≡ d) (h : a ↝ b) (v : Term n) →
            run (change e f h) v ≡ run h v
  changed refl refl h v = refl

  -- Changing the enclosing family leaves the calls and their order intact.
  through-run : ∀ (A : Body n) {a b : Term n} (h : a ↝ b) v →
                run (through A h) v ≡ run h v
  through-run A (cast _) v = refl
  through-run A (use B t) v = changed (filled A B point star star) (filled A B point t star)
                                      (use (fill A B point) t) v
  through-run A (then-do g h) v rewrite through-run A g v | through-run A h (run g v) = refl

  at-seed : Sub zero 2
  at-seed = images F.u (λ ())

  undone : ∀ t → sub F.test (sub at-seed t) ≡ t
  undone star = refl
  undone z = refl
  undone (R a b) rewrite undone a | undone b = refl

-- Apply a chosen section to u = S(*,*) with motive t ↦ Q(T(t,t)).
-- Testing T at the point and S at the variable recovers exactly the
-- constant-Unit, point-method observation of the original section.
transfer : Section → F.x ↝ F.y
transfer h = through (call F.T first first) (reindex at-seed h)

same-run : ∀ h → F.pattern-of (transfer h) ≡ run h star
same-run h = trans (cong (sub F.test)
    (trans (through-run (call F.T first first) (reindex at-seed h) star)
           (naturality at-seed h star)))
  (undone (run h star))

forced : (h : Section) → Ready (form (run h star))
forced h with G.forced (transfer h)
... | p rewrite same-run h = p

-- Conversely, freely add calls with constant index before and after
-- the mandatory call at z. Every permitted normalized tree is realized.
private
  prefix : ∀ {x} → Based x → Σ (star {zero} ↝ star) λ h → form (run h star) ≡ x
  prefix begin = cast same , refl
  prefix (push b p) with prefix p
  ... | h , e rewrite sym e = then-do h (use point (raw b)) ,
    cong (combine (form (run h star))) (quote-live b)

realize : ∀ {x} → Ready x → Σ Section λ h → form (run h star) ≡ x
realize (hit p) with prefix p
... | h , e = then-do h (use first z) , cong (λ a → combine a (up eye)) e
realize (more b p) with realize p
... | h , e rewrite sym e = then-do h (use neutral (raw b)) ,
  cong (combine (form (run h star))) (quote-live b)

-- At the constructor every scrutinee becomes the point. The section
-- therefore computes to the method even with an opaque family and d.
compute : (h : Section) → fst (E.build (reindex close h)) D.≃ D.arg tt
compute h = detect _ (join (identical
  (trans (actual (reindex close h)) (naturality close h star)))
  (collapse (run h star) same))

-- Keep the supplied Unit method d independent of the substitution
-- z ↦ *. Only the argument of the chosen section is closed here.
compute-unit : ∀ {a b : Term zero} (h : a ↝ b) d → run (reindex close h) d ≈ d
compute-unit (cast _) d = same
compute-unit (use A t) d = join (identical
   (changed (sym (applied close A star star)) (sym (applied close A t star))
            (use (replace close A) (sub close t)) d))
   (join (under same (collapse t same)) (beta d))
compute-unit (then-do g h) d =
  join (compute-unit h (run (reindex close g) d)) (compute-unit g d)
