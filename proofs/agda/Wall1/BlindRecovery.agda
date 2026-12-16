{-# OPTIONS --safe --without-K #-}

-- Decode the hidden value without knowing (or fixing) a direct
-- program. The right children on the outer left branch are the
-- surviving calls. At least one is the argument itself.
module Wall1.BlindRecovery where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Unit using (⊤; tt)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import LawV2.SelfContainmentGenerativity using
  (_⊎_; inl; inr; ¬_; ⊥-elim; _≤_; _<_; z≤n; s≤s; ≤-refl; ≤-trans; sym; trans; cong)
open import Wall1.OpenNormalization
open import Wall1.UnitFactors
open import Wall1.ReplyGrammar using (Based; begin; push; Ready; hit; more; forced)
open import Wall1.TerminalRecovery using (U; _[_])
open import Wall1.DirectedEvidence using (_↝_; reindex)
open import Wall1.ObservedProgram using (run; actual; naturality)
open import Wall1.PointObservation using (reply)
import Wall1.FixedIndices as F
import Wall1.UseSection as S
import Wall1.ReverseOrder as O

private
  variable
    x y : Form
    t b : Live

  compare : ∀ i j → (i ≤ j) ⊎ (j < i)
  compare zero j = inl z≤n
  compare (suc i) zero = inr (s≤s z≤n)
  compare (suc i) (suc j) with compare i j
  ... | inl p = inl (s≤s p)
  ... | inr p = inr (s≤s p)

-- Keep a shortest right child seen so far, preferring the new
-- candidate in a tie. pt is the empty accumulator.
take : Form → Live → Form
take pt b = up b
take (up a) b with compare (depth b) (depth a)
... | inl _ = up b
... | inr _ = up a

scan : Live → Form
scan eye = pt
scan (pad b) = up b
scan (fork a b) = take (scan a) b

recover : Form → Form
recover pt = pt
recover (up a) = scan a

private
  Large : Live → Form → Set
  Large t pt = ⊤
  Large t (up a) = depth t ≤ depth a

  grows : ∀ a t → depth t ≤ depth (a ∙ t)
  grows a t rewrite additive a t = O.pad (depth a) (depth t)

  retain : ∀ x b t → Large t x → Large t (take x (b ∙ t))
  retain pt b t p = grows b t
  retain (up a) b t p with compare (depth (b ∙ t)) (depth a)
  ... | inl _ = grows b t
  ... | inr _ = p

  found : ∀ x t → Large t x → take x t ≡ up t
  found pt t _ = refl
  found (up a) t p with compare (depth t) (depth a)
  ... | inl _ = refl
  ... | inr q = ⊥-elim (O.absurd (≤-trans q p))

  stays : ∀ b t → take (up t) (b ∙ t) ≡ up t
  stays eye t = found (up t) t ≤-refl
  stays (pad b) t with compare (suc (depth (b ∙ t))) (depth t)
  ... | inl p = ⊥-elim (O.absurd (≤-trans (s≤s (grows b t)) p))
  ... | inr _ = refl
  stays (fork _ b) t with compare (suc (depth (b ∙ t))) (depth t)
  ... | inl p = ⊥-elim (O.absurd (≤-trans (s≤s (grows b t)) p))
  ... | inr _ = refl

  step′ : ∀ x b t → recover (combine x (up b) · up t) ≡
                      take (recover (x · up t)) (b ∙ t)
  step′ pt b t = refl
  step′ (up _) b t = refl

  before : Based x → ∀ t → Large t (recover (x · up t))
  before begin t = tt
  before (push {a} b p) t rewrite step′ a b t = retain (recover (a · up t)) b t (before p t)

  after : Ready x → ∀ t → recover (x · up t) ≡ up t
  after (hit {a} p) t rewrite step′ a eye t = found (recover (a · up t)) t (before p t)
  after (more {a} b p) t rewrite step′ a b t | after p t = stays b t

inverse : ∀ {x} → Ready x → ∀ v → recover (x · v) ≡ v
inverse {pt} p pt = refl
inverse {up _} p pt = refl
inverse p (up t) = after p t

decode : U → Form
decode u = recover (form u)

law : ∀ a → Ready (form a) → ∀ v → decode (a [ v ]) ≡ form v
law a p v = trans (cong recover (action a v)) (inverse p (form v))

transfer : (h : F.x ↝ F.y) → ∀ v → decode (F.response h v) ≡ form v
transfer h v = trans (cong decode (F.instantiate h v)) (law (F.pattern-of h) (forced h) v)

value : S.Section → U → U
value h v = reply (reindex (images v (λ ())) h)

special : ∀ h v → value h v ≡ run h star [ v ]
special h v = trans (actual (reindex (images v (λ ())) h)) (naturality (images v (λ ())) h star)

section : ∀ h v → decode (value h v) ≡ form v
section h v = trans (cong decode (special h v)) (law (run h star) (S.forced h) v)

-- In particular a test cannot be evaded by picking a different
-- generic derivation per history. Only the delivered terms are seen.
separate : ∀ (h k : F.x ↝ F.y) v w → F.response h v ≈ F.response k w → v ≈ w
separate h k v w e = reflect (trans (sym (transfer h v))
  (trans (cong recover (canonical e)) (transfer k w)))

disjoint : ∀ h k v w → value h v ≈ value k w → v ≈ w
disjoint h k v w e = reflect (trans (sym (section h v))
  (trans (cong recover (canonical e)) (section k w)))
