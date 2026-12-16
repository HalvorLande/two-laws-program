{-# OPTIONS --safe --without-K #-}

-- Direct sections *after* Unit elimination is available. We vary the
-- program with the history, requiring only that its returned expression
-- admit some generic lift. The verifier need not see that lift.
module Wall1.SectionBoundary where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import LawV2.SelfContainmentGenerativity using
  (¬_; ⊥; ⊥-elim; Fin; _≤_; Injective; fin-inj-le; sym; trans; cong)
open import Wall1.OpenNormalization
open import Wall1.UnitFactors
open import Wall1.DirectedEvidence using (_↝_; use; then-do; reindex)
open import Wall1.ObservedProgram using (run; actual)
open import Wall1.PointObservation using (reply)
open import Wall1.TerminalRecovery using (U; _[_]; congruent; plug)
open import Wall1.BlindRecovery
open import Wall1.AdaptiveChecks using (Hit; tag; distinct-tag)
open import Wall1.MixedQuery using (rigid; Universal)
import Wall1.UseSection as S
import Wall1.FixedIndices as F
import Wall1.ReplyGrammar as G
import Wall1.OpenSection as O

private
  variable
    n : Nat
    v w r : U

Lift : U → U → Set
Lift t r = Σ S.Section λ h → r ≈ value h t

Fixed : U → U → Set
Fixed t r = Σ (F.x ↝ F.y) λ h → r ≈ F.response h t

-- These two presentations have exactly the same sets of possible replies.
to-fixed : Lift v r → Fixed v r
to-fixed {v} (h , e) = S.transfer h , join e (identical (trans (special h v)
  (trans (sym (cong (_[ v ]) (S.same-run h))) (sym (F.instantiate (S.transfer h) v)))))

to-section : Fixed v r → Lift v r
to-section {v} (h , e) with S.realize (G.forced h)
... | k , eq = k , join e (join (identical (F.instantiate h v))
  (join (congruent (reflect {x = F.pattern-of h} {y = run k star} (sym eq)) v)
        (back (identical (special k v)))))

-- Arbitrary extra operations may still occur in the derivation.
-- Closing only the argument must compute with those operations open.
with-parameters : (h : O.Open n) → O.Compute h → (σ : Sub n zero) →
                  Lift (image σ) (reply (reindex σ h))
with-parameters h p σ = O.section h , identical (trans (actual (reindex σ h))
  (trans (O.factor-raw h p σ) (sym (special (O.section h) (image σ)))))

read-back : Lift v r → decode r ≡ form v
read-back {v} (h , e) = trans (cong recover (canonical e)) (section h v)

unique-input : Lift v r → Lift w r → v ≈ w
unique-input a b = reflect (trans (sym (read-back a)) (read-back b))

-- An encoder may know the entire history. The output must come
-- from its record. No uniform direct program is assumed or given.
lower : ∀ {m k} (save : Fin m → Fin k) (out : Fin k → U) →
        (∀ i → Lift (tag i) (out (save i))) → m ≤ k
lower {m} {k} save out valid = fin-inj-le save inj
  where
  inj : Injective save
  inj {i} {j} e = distinct-tag i j (unique-input (valid i) (again e (valid j)))
    where
    again : ∀ {a b} → a ≡ b → Lift (tag j) (out b) → Lift (tag j) (out a)
    again refl h = h

-- A matching finite service on that family, or the normal form
-- as a sufficient record when there is no fixed cardinality.
one two : S.Section
one = use first z
two = then-do one (use neutral z)

upper : ∀ {m} → Σ (Fin m → U) λ out → ∀ i → Lift (tag i) (out i)
upper = (λ i → value one (tag i)) , λ i → one , same

saved : ∀ t → Lift t (value one (read (form t)))
saved t = one , join (identical (special one _))
  (join (plug (run one star) (back (reduce t))) (back (identical (special one t))))

-- The same positive equation cannot specify this range of eligible
-- outputs. Two admitted programs already force totality at each
-- live t, even if the equation uses an independent reference.
private
  first-value : ∀ v → value one v ≈ R star v
  first-value v = identical (special one v)

  second-value : ∀ v → value two v ≈ R (R star v) v
  second-value v = identical (special two v)

  live-replies : ¬ (v ≈ star) → Lift v r → ¬ (r ≈ star)
  live-replies {v} live ok e = live (reflect (trans (sym (read-back ok)) (cong recover (canonical e))))

  different : ¬ (v ≈ star) → ¬ (value one v ≈ value two v)
  different {v} live e with form v in p
  ... | pt = live (reflect p)
  ... | up t = impossible (canonical (join (back (first-value v)) (join e (second-value v)))) p
    where
    impossible : ∀ {x} → combine pt x ≡ combine (combine pt x) x → x ≡ up t → ⊥
    impossible eq refl with eq
    ... | ()

common-law : ∀ A B v → ¬ (v ≈ star) → (∀ r → Lift v r → Hit A B r) → Universal A B
common-law A B v l ok = rigid A B (value one v) (value two v)
  (live-replies l (one , same)) (live-replies l (two , same))
  (different l) (ok _ (one , same)) (ok _ (two , same))

point-excluded : ¬ (v ≈ star) → ¬ Lift v star
point-excluded live ok = live-replies live ok same
