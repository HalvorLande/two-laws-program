{-# OPTIONS --safe --without-K #-}

-- Passing both inputs through the same live expression reflects
-- existence of direct transfer, even if the expression duplicates them.
module Wall1.AnswerChannel where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Bool using (true; false)
open import Agda.Builtin.Sigma using (_,_)
open import LawV2.SelfContainmentGenerativity using
  (Fin; ¬_; ⊥-elim; _≤_; trans; sym; cong)
open import Wall1.OpenNormalization
open import Wall1.DirectedEvidence hiding (through)
open import Wall1.TerminalRecovery using (U; _[_]; plug; congruent; collapse)
open import Wall1.UnitFactors
open import Wall1.LinkedTransfer using (pruned)
import Wall1.FixedIndices as F
import Wall1.BitRequests as B

preserve : ∀ H {s t : U} → s ↝ t → H [ s ] ↝ H [ t ]
preserve star e = cast same
preserve z e = e
preserve (R a b) e = map-R (preserve a e) (preserve b e)

-- A skip can still be used. Restrict it to the base in the source.
cancel-live : ∀ a s t → raw (a ∙ s) ⊑ raw (a ∙ t) → raw s ⊑ raw t
cancel-live eye s t e = e
cancel-live (pad a) s t (skip ())
cancel-live (pad a) s t (keep _ r) = cancel-live a s t r
cancel-live (fork a b) s t (skip l) =
  cancel-live a s t (cut-down (skip (self _)) l)
cancel-live (fork a b) s t (keep _ r) = cancel-live b s t r

private
  pull : ∀ a s t → read (up a · s) ↝ read (up a · t) → read s ↝ read t
  pull a pt _ h = forward _
  pull a (up s) pt h = ⊥-elim (active (a ∙ s) (cycle h (forward _)))
  pull a (up s) (up t) h = compile (cancel-live a s t (pruned (a ∙ s) (a ∙ t) h))

recover : ∀ H → ¬ (H ≈ star) → ∀ s t → H [ s ] ↝ H [ t ] → s ↝ t
recover H live s t h with form H in e
... | pt = ⊥-elim (live (reflect e))
... | up a = then-do (cast (reduce s)) (then-do (pull a (form s) (form t)
  (then-do (cast (back (law s))) (then-do h (cast (law t))))) (cast (back (reduce t))))
  where
  law : ∀ x → H [ x ] ≈ read (up a · form x)
  law x = join (reduce (H [ x ])) (identical (cong read
    (trans (action H x) (cong (_· form x) e))))

module Chosen (h : F.x ↝ F.y) where
  lift : ∀ {s t} → s ↝ t → F.response h s ↝ F.response h t
  lift {s} {t} e = change (sym (F.instantiate h s)) (sym (F.instantiate h t))
    (preserve (F.pattern-of h) e)

  pull-back : ∀ s t → F.response h s ↝ F.response h t → s ↝ t
  pull-back s t e = recover (F.pattern-of h) (F.active h) s t
    (change (F.instantiate h s) (F.instantiate h t) e)

  -- All 2^n patterns on actual replies, for EVERY prior choice of h.
  module Menu (n : Nat) where
    start : Fin n → U
    start i = F.response h (B.B (B.single i))

    view : B.Bits n → U
    view v = F.response h (B.B v)

    module C = B.Capacity n (λ i t → start i ↝ t)

    reads : ∀ v i → B.Answer (start i ↝ view v) (v i)
    reads v i with v i in e
    ... | true = lift (B.yes i v e)
    ... | false = λ a → wrong (trans (sym e) (B.read i v (pull-back _ _ a)))
      where
      wrong : ¬ (false ≡ true)
      wrong ()

    lower : ∀ {k} (save : B.Bits n → Fin k) (ask′ : Fin k → B.Bits n) →
      (∀ v i → B.Answer (start i ↝ view v) (ask′ (save v) i)) → B.power n ≤ k
    lower = C.lower-on view reads

    upper : C.Service (B.power n)
    upper = C.upper (λ i t → decide (start i) t)
