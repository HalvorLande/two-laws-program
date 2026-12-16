{-# OPTIONS --safe --without-K #-}

-- Recognition and reconstruction of direct replies. Blind recovery
-- proposes the input. Checking the whole graft and the reply grammar
-- decides whether any program could have produced the observation.
module Wall1.ReplyDecision where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Agda.Builtin.Unit using (⊤; tt)
open import LawV2.SelfContainmentGenerativity using
  (¬_; ⊥; ⊥-elim; _⊎_; inl; inr; trans; sym; cong; subst)
open import Wall1.OpenNormalization using (star; _≈_)
open import Wall1.TerminalRecovery using (U)
open import Wall1.UnitFactors
open import Wall1.DirectedEvidence using (Dec; _↝_)
open import Wall1.ReplyGrammar using (Based; begin; push; Ready; hit; more; forced; realize)
open import Wall1.BlindRecovery using (recover; inverse)
open import Wall1.RetentionView using (eq)
import Wall1.FixedIndices as F

private
  variable
    a b c d : Live
    x y v w : Form

  unpad : pad a ≡ pad b → a ≡ b
  unpad refl = refl

  left : fork a b ≡ fork c d → a ≡ c
  left refl = refl

  right : fork a b ≡ fork c d → b ≡ d
  right refl = refl

-- Match every copy of the proposed input. At a whole-tree match,
-- eye already supplies a quotient, even if the input itself branches.
divide : ∀ v r → Dec (Σ Live λ p → p ∙ v ≡ r)
divide v eye with eq v eye
... | inl e = inl (eye , e)
... | inr no = inr (λ { (eye , e) → no e })
divide v (pad b) with eq v (pad b)
... | inl e = inl (eye , e)
... | inr no with divide v b
...   | inl (p , e) = inl (pad p , cong pad e)
...   | inr bad = inr (λ { (eye , e) → no e ; (pad p , e) → bad (p , unpad e) })
divide v (fork a b) with eq v (fork a b)
... | inl e = inl (eye , e)
... | inr no with divide v a | divide v b
...   | inl (p , e) | inl (q , f) =
  inl (fork p q , trans (cong (λ t → fork t (q ∙ v)) e) (cong (fork a) f))
...   | inr bad | _ = inr (λ { (eye , e) → no e ; (fork p _ , e) → bad (p , left e) })
...   | _ | inr bad = inr (λ { (eye , e) → no e ; (fork _ q , e) → bad (q , right e) })

-- Invert the two grammar rules without guessing how many calls occurred.
private
  Base : Form → Set
  Base pt = ⊤
  Base (up eye) = ⊥
  Base (up (pad _)) = ⊤
  Base (up (fork a _)) = Based (up a)

  base : Based x → Base x
  base begin = tt
  base (push {pt} b p) = tt
  base (push {up a} b p) = p

  based-live : ∀ a → Dec (Based (up a))
  based-live eye = inr base
  based-live (pad b) = inl (push b begin)
  based-live (fork a b) with based-live a
  ... | inl p = inl (push b p)
  ... | inr no = inr (λ h → no (base h))

based? : ∀ x → Dec (Based x)
based? pt = inl begin
based? (up a) = based-live a

private
  Last : Form → Set
  Last pt = ⊥
  Last (up eye) = ⊥
  Last (up (pad b)) = b ≡ eye
  Last (up (fork a b)) = Ready (up a) ⊎ (Σ (b ≡ eye) λ _ → Based (up a))

  last : Ready x → Last x
  last (hit {pt} _) = refl
  last (hit {up a} p) = inr (refl , p)
  last (more {pt} b p) = ⊥-elim (last p)
  last (more {up a} b p) = inl p

  required : ¬ (Ready (up a)) → Ready (up (fork a b)) → Σ (b ≡ eye) λ _ → Based (up a)
  required no h with last h
  ... | inl p = ⊥-elim (no p)
  ... | inr p = p

  ready-live : ∀ a → Dec (Ready (up a))
  ready-live eye = inr last
  ready-live (pad b) with eq b eye
  ... | inl refl = inl (hit begin)
  ... | inr no = inr (λ h → no (last h))
  ready-live (fork a b) with ready-live a
  ... | inl p = inl (more b p)
  ... | inr no with eq b eye | based-live a
  ...   | inl refl | inl p = inl (hit p)
  ...   | inr bad | _ = inr (λ h → bad (fst (required no h)))
  ...   | _ | inr bad = inr (λ h → bad (snd (required no h)))

ready? : ∀ x → Dec (Ready x)
ready? pt = inr last
ready? (up a) = ready-live a

Reply : Form → Form → Set
Reply v r = Σ Form λ x → Σ (Ready x) λ _ → x · v ≡ r

-- A live right factor has at most one quotient. If that quotient is
-- outside the grammar, no alternative pattern can repair the mismatch.
decide : ∀ v r → Dec (Reply v r)
decide pt pt = inl (up (pad eye) , hit begin , refl)
decide pt (up r) = inr (λ { (pt , _ , ()) ; (up _ , _ , ()) })
decide (up v) pt = inr (λ { (pt , h , _) → last h })
decide (up v) (up r) with divide v r
... | inr no = inr (λ { (up p , _ , e) → no (p , un-up e) })
... | inl (p , e) with ready? (up p)
...   | inl h = inl (up p , h , cong up e)
...   | inr no = inr (λ { (x , h , k) →
  no (subst Ready (faithful x (up p) v (trans k (sym (cong up e)))) h) })

input : ∀ v r → Reply v r → recover r ≡ v
input v r (x , h , e) = trans (cong recover (sym e)) (inverse h v)

-- Equality identifies both the live input and the normalized pattern.
-- It need not identify the original derivation that realized the pattern.
unique : Ready x → Ready y → ¬ (v ≡ pt) → x · v ≡ y · w → Σ (v ≡ w) λ _ → x ≡ y
unique {v = pt} h k live e = ⊥-elim (live refl)
unique {x} {y} {up t} {w} h k live e = same , faithful x y t (trans e (cong (y ·_) (sym same)))
  where
  same : up t ≡ w
  same = trans (sym (inverse h (up t))) (trans (cong recover e) (inverse k w))

Possible : Form → Set
Possible r = Σ Form λ v → Reply v r

possible? : ∀ r → Dec (Possible r)
possible? r with decide (recover r) r
... | inl h = inl (recover r , h)
... | inr no = inr (λ { (v , h) → no (subst (λ t → Reply t r) (sym (input v r h)) h) })

-- The syntax test gives actual direct programs at the original indices.
Transfer : U → U → Set
Transfer v r = Σ (F.x ↝ F.y) λ h → F.response h v ≈ r

private
  law : ∀ (h : F.x ↝ F.y) v → form (F.response h v) ≡ form (F.pattern-of h) · form v
  law h v = trans (cong form (F.instantiate h v)) (action (F.pattern-of h) v)

from-transfer : ∀ v r → Transfer v r → Reply (form v) (form r)
from-transfer v r (h , e) = form (F.pattern-of h) , forced h , trans (sym (law h v)) (canonical e)

to-transfer : ∀ v r → Reply (form v) (form r) → Transfer v r
to-transfer v r (x , p , e) with realize p
... | h , f = h , reflect (trans (law h v) (trans (cong (_· form v) f) e))

transfer? : ∀ v r → Dec (Transfer v r)
transfer? v r with decide (form v) (form r)
... | inl h = inl (to-transfer v r h)
... | inr no = inr (λ h → no (from-transfer v r h))

Produced : U → Set
Produced r = Σ U λ v → Transfer v r

produced? : ∀ r → Dec (Produced r)
produced? r with possible? (form r)
... | inl (v , h) = inl (read v , to-transfer (read v) r
  (subst (λ t → Reply t (form r)) (sym (quote-form v)) h))
... | inr no = inr (λ { (v , h) → no (form v , from-transfer v r h) })

unique-transfer : ∀ (h k : F.x ↝ F.y) v w → ¬ (v ≈ star) → F.response h v ≈ F.response k w →
                  Σ (v ≈ w) λ _ → F.pattern-of h ≈ F.pattern-of k
unique-transfer h k v w live e with unique {v = form v} {w = form w} (forced h) (forced k)
  (λ p → live (reflect p)) (trans (sym (law h v)) (trans (canonical e) (law k w)))
... | same , pattern-eq = reflect same , reflect pattern-eq

-- At the point, even patterns with different numbers of calls agree.
point-loss : ¬ (∀ {x y} → Ready x → Ready y → x · pt ≡ y · pt → x ≡ y)
point-loss h with h (hit begin) (more eye (hit begin)) refl
... | ()

module Checks where
  private
    accepts : ∀ {A : Set} → Dec A → Bool
    accepts (inl _) = true
    accepts (inr _) = false

    -- A valid reply need not itself be a valid program pattern.
    nested : Form
    nested = up (pad (pad eye))

    not-ready : accepts (ready? nested) ≡ false
    not-ready = refl

    possible : accepts (possible? nested) ≡ true
    possible = refl

    wrong-input : accepts (decide (up eye) nested) ≡ false
    wrong-input = refl

    -- Here scan finds a candidate of the right depth but a second
    -- branch at that same depth is incompatible with the candidate.
    mismatch : Form
    mismatch = up (fork (pad (pad eye)) (fork eye eye))

    bad-branch : accepts (possible? mismatch) ≡ false
    bad-branch = refl

    no-base : accepts (possible? (up (fork eye eye))) ≡ false
    no-base = refl

    point : accepts (possible? pt) ≡ true
    point = refl
