{-# OPTIONS --safe --without-K #-}

-- The client has just Unit and its point.  It may perform the old
-- computation at a returned argument, or hold its old result fixed.
module Wall1.PointObservation where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Unit using (⊤; tt)
open import Agda.Builtin.Sigma using (Σ; _,_; fst)
open import Agda.Builtin.Nat using (zero)
open import LawV2.SelfContainmentGenerativity using
  (¬_; _×_; _,_; fzero; ⊥-elim; inl; inr; sym; trans; cong)
open import Wall1.OpenNormalization hiding (necessary; sufficient)
open import Wall1.DirectedEvidence
import Wall1.PointSyntax as U
import Wall1.SuffixSyntax as D
import Wall1.TerminalEvidence as E
import Wall1.TiedEvidence as T

private
  variable
    x y : Term 1
    p q : Term zero
    a b : U.Tm ⊤

-- Specialize Q to constant Unit and d to the constructor in the
-- compiled term itself. All scrutinees are left intact.
observe : D.Expr ⊤ ⊤ → Term zero
observe e = E.term (D.forget (λ _ → U.pt) e)

reply : p ↝ q → Term zero
reply h = observe (fst (E.build h))

-- The converse works even on raw direct terms without a typing
-- hypothesis. There is exactly one evidence variable.
private
  parts : ∀ (a b : Term zero) → R a b ≈ star → (a ≈ star) × (b ≈ star)
  parts a b eq with split (nf a) (nf b) (sound eq)
    where
    split : ∀ (a b : Term zero) → contract a b ≡ star → (a ≡ star) × (b ≡ star)
    split a star h = h , refl
    split a z ()
    split a (R _ _) ()
  ... | i , j = complete a star i , complete b star j

  lift : ∀ (a : U.Tm ⊤) → E.index (E.term a) ≡ a
  lift U.pt = refl
  lift (U.v tt) = refl
  lift (U.rec a b) rewrite lift a | lift b = refl

  reflect : ∀ (t : U.Tm ⊤) → E.term t ≈ star → t U.≈ U.pt
  reflect t e = U.complete (trans (sym (cong U.nf (lift t))) (U.sound (E.preserve e)))

detect : ∀ e → observe e ≈ star → e D.≃ D.arg tt
detect (D.arg tt) _ = D.rid
detect (D.call A e t) ok with parts (observe e) (E.term t) ok
... | h , k = D.via (D.inside U.same (detect e h) (reflect t k)) D.compute

project : ∀ e → e D.≃ D.arg tt → observe e ≈ star
project e h = E.reflect (D.forget-eq (λ _ → U.pt) h)

-- Replaying the registered schema with a fresh method in BOTH
-- positions always succeeds. Constraining the old endpoint is extra.
local : ∀ (t : Term zero) → R t star ≈ t
local = beta

Fixed : Term zero → Set
Fixed t = R t star ≈ star

read : Fixed p → p ≈ star
read e = join (back (beta _)) e

write : p ≈ star → Fixed p
write e = join (beta _) e

-- A different position in an old computation can also observe it.
scrutinee : R star p ≈ star → p ≈ star
scrutinee {p} e with parts star p e
... | _ , h = h

Passed : (h : x ↝ y) → Set
Passed h = Fixed (reply (reindex T.opaque-test h))

private
  live : T.Live neutral
  live e with sound e
  ... | ()

-- No equality of the indices is required as a premise. One successful
-- constructor comparison at ANY live test forces open convertibility.
rigid : (h : x ↝ y) → ∀ A → T.Live A →
        reply (reindex (T.trial A) h) ≈ star → x ≈ y
rigid h A ok pass = T.silent h (T.LiveTest.point-reflects A ok (T.trace h) cleared)
  where
  g = reindex (T.trial A) h
  cleared = join (back (identical (T.map-trace (T.trial A) h)))
                 (T.vanishes g (detect _ pass))

necessary : (h : x ↝ y) → Passed h → x ≈ y
necessary h p = rigid h neutral live (read p)

sufficient : x ≈ y → Σ (x ↝ y) Passed
sufficient e = cast e , beta star

-- Only ask the point question IF the constant-fresh operation ties
-- the endpoints. The original service on every tie is equivalent at
-- the level of existence, not necessarily for the same program.
One : Term 1 → Term 1 → Set
One x y = Σ (T.Move x y) λ h →
  (sub T.opaque-test (sub T.V.forget x) ≈ sub T.opaque-test (sub T.V.forget y) → Passed h)

all : ∀ x y → One x y → T.Service x y
all x y (h , ok) = T.enough x y h (λ e → necessary h (ok e))

one : ∀ x y → T.Service x y → One x y
one x y (h , ok) = h , (λ e → write (project _ (ok T.opaque-test e)))

separated : ¬ One T.u T.v
separated h = T.impossible (all T.u T.v h)

-- The positive registered case. At a point scrutinee the particular
-- open transfer below reduces, including for the original generic Q.
move : T.u ↝ T.v
move = use (call fzero first first) T.u

point-case : ∀ σ → sub σ T.u ≈ star → T.Keeps (reindex σ move)
point-case σ eq = T.keeps (reindex σ move)
  (join (identical (T.map-trace σ move)) eq)

neutral-case : ¬ Passed move
neutral-case h with sound (necessary move h)
... | ()
