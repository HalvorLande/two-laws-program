{-# OPTIONS --safe --without-K #-}

-- An earlier program is fixed. The new consumer is owed just the
-- truth of specified comparisons. Which histories may share a record?
module Wall1.RetentionView where

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.SelfContainmentGenerativity using
  (¬_; ⊥; ⊥-elim; _⊎_; inl; inr; cong; sym; trans)
open import Wall1.UnitFactors
open import Wall1.OpenNormalization
open import Wall1.TerminalRecovery using (U; _[_]; congruent; plug)
open import Wall1.DirectedEvidence using (_↝_; Dec)
import Wall1.FixedIndices as F

private
  variable
    a b c q t v w : Live
    x y : Form

eq : ∀ (a b : Live) → Dec (a ≡ b)
eq eye eye = inl refl
eq eye (pad _) = inr (λ ())
eq eye (fork _ _) = inr (λ ())
eq (pad _) eye = inr (λ ())
eq (pad a) (pad b) with eq a b
... | inl refl = inl refl
... | inr n = inr (λ { refl → n refl })
eq (pad _) (fork _ _) = inr (λ ())
eq (fork _ _) eye = inr (λ ())
eq (fork _ _) (pad _) = inr (λ ())
eq (fork a b) (fork c d) with eq a c | eq b d
... | inl refl | inl refl = inl refl
... | inr n | _ = inr (λ { refl → n refl })
... | _ | inr n = inr (λ { refl → n refl })

equal : ∀ (a b : Form) → Dec (a ≡ b)
equal pt pt = inl refl
equal pt (up _) = inr (λ ())
equal (up _) pt = inr (λ ())
equal (up a) (up b) with eq a b
... | inl e = inl (cong up e)
... | inr n = inr (λ e → n (un-up e))

-- Concrete registered shape from the earlier two-selector experiment.
-- The expectation is calibrated to the same program at an independently
-- specified history q. It need not have been saved with the payload.
module Fixed (h : F.x ↝ F.y) where
  Yes : Form → Form → Set
  Yes v q = F.accept h (read v) (F.response h (read q))

  accept : x ≡ y → Yes x y
  accept refl = beta _

  detect : ∀ x y → Yes x y → x ≡ y
  detect v q h′ = trans (sym (quote-form v))
    (trans (canonical (F.reflects h _ _ (join (back (beta _)) h′))) (quote-form q))

  -- Independently reindexing the complete program instances has the
  -- same YES set as substitution on the normalized history arguments.
  after : Form → Form → Form → Form → Set
  after v q s t = F.accept h (read v [ read s ]) (F.response h (read q [ read t ]))

  private
    law : ∀ v t → form (read v [ read t ]) ≡ v · t
    law v t = trans (action (read v) (read t)) (trans
      (cong (_· form (read t)) (quote-form v)) (cong (v ·_) (quote-form t)))

  only : ∀ v q s t → after v q s t → v · s ≡ q · t
  only v q s t e = trans (sym (law v s)) (trans
    (canonical (F.reflects h _ _ (join (back (beta _)) e))) (law q t))

  enough : ∀ v q s t → v · s ≡ q · t → after v q s t
  enough v q s t e = join (beta _) (join (identical (F.instantiate h _))
    (join (plug (F.pattern-of h) (reflect (trans (law v s) (trans e (sym (law q t))))))
      (back (identical (F.instantiate h _)))))

-- A request has a source reindexing and an independently fixed
-- expected history. Form includes the point as well as open terms.
record Check : Set where
  constructor ask-for
  field
    change target : Form
open Check public

Hit : Form → Check → Set
Hit v r = v · change r ≡ target r

-- "Visible" means a request isolating that input. A change sending
-- the shared name to the point cannot isolate any input.
module Policy {I : Set} (requests : I → Check) where
  Visible : Form → Set
  Visible v = Σ I λ i → Σ Live λ t → Σ (change (requests i) ≡ up t) λ _ → Hit v (requests i)

  Passes : Form → Form → Set
  Passes v w = ∀ i → Hit v (requests i) → Hit w (requests i)

  singles : Visible x → Passes x y → x ≡ y
  singles {x} {y} (i , t , c , hit) h = faithful x y t
    (trans (sym (cong (x ·_) c)) (trans hit
      (trans (sym (h i hit)) (cong (y ·_) c))))

  invisible : ¬ Visible x → ∀ y → Passes x y
  invisible {x} no y i hit with change (requests i) in c
  ... | pt = trans (constant y) (trans (sym (constant x)) hit)
    where
    constant : ∀ a → a · pt ≡ pt
    constant pt = refl
    constant (up _) = refl
  ... | up t = ⊥-elim (no (i , t , c , trans (cong (x ·_) c) hit))

  -- The trusted record may be anything. Soundness and completeness
  -- imply the separation requirement even for propositional answers.
  module Reader {D : Set} (save : Form → D) (yes : D → I → Set)
                (sound′ : ∀ v i → yes (save v) i → Hit v (requests i))
                (answers : ∀ v i → Hit v (requests i) → yes (save v) i) where
    reuse : save x ≡ save y → Passes x y
    reuse {x} {y} e i h = sound′ y i (transport e (answers x i h))
      where
      transport : ∀ {d d′} → d ≡ d′ → yes d i → yes d′ i
      transport refl p = p

    must : Visible x → save x ≡ save y → x ≡ y
    must v e = singles v (reuse e)

  -- Conversely an explicit decision of visibility gives a minimal
  -- implementable view. No search through the set I is necessary.
  data Key : Set where
    outside : Key
    known : Form → Key

  module Decide (visible : ∀ v → Dec (Visible v)) where
    save : Form → Key
    save v with visible v
    ... | inl _ = known v
    ... | inr _ = outside

    yes : Key → I → Set
    yes outside i = Σ (change (requests i) ≡ pt) λ _ → target (requests i) ≡ pt
    yes (known v) i = Hit v (requests i)

    private
      gone : ∀ x → x · pt ≡ pt
      gone pt = refl
      gone (up _) = refl

    sound′ : ∀ v i → yes (save v) i → Hit v (requests i)
    sound′ v i h with visible v
    ... | inl _ = h
    ... | inr _ = trans (cong (v ·_) (fst h)) (trans (gone v) (sym (snd h)))

    answers : ∀ v i → Hit v (requests i) → yes (save v) i
    answers v i h with visible v
    ... | inl _ = h
    ... | inr no with change (requests i) in e
    ...   | pt = refl , trans (sym h) (gone v)
    ...   | up t = ⊥-elim (no (i , t , e , trans (cong (v ·_) e) h))

    minimal : ∀ v w → Passes v w → Passes w v → save v ≡ save w
    minimal v w l r with visible v | visible w
    ... | inl a | inl _ = cong known (singles a l)
    ... | inl a | inr b = ⊥-elim (b (move (singles a l) a))
      where
      move : ∀ {v w} → v ≡ w → Visible v → Visible w
      move refl x = x
    ... | inr b | inl a = ⊥-elim (b (move (singles a r) a))
      where
      move : ∀ {v w} → v ≡ w → Visible v → Visible w
      move refl x = x
    ... | inr _ | inr _ = refl

-- The schedules below vary different inputs. The first one already
-- assumes an independent comparison history q, fixed before the move.
joint : Live → Form → Check
joint q t = ask-for t (up q · t)

source : Live → Form → Check
source q t = ask-for t (up q)

expectation : Live → Form → Check
expectation q t = ask-for (up eye) (up q · t)

separate : Live → Σ Form (λ _ → Form) → Check
separate q (s , t) = ask-for s (up q · t)

together : ∀ q v → Policy.Visible (joint q) v → v ≡ up q
together q v (pt , t , () , _)
together q v (up t , .t , refl , e) = faithful v (up q) t e

initial : ∀ q → Policy.Visible (joint q) (up q)
initial q = up eye , eye , refl , refl

id-form : ∀ a → a · up eye ≡ a
id-form pt = refl
id-form (up a) = cong up (id-r a)

source-only : ∀ v q → Policy.Visible (source q) (up v) → v ≼ q
source-only v q (pt , _ , () , _)
source-only v q (up t , .t , refl , h) = t , un-up h

source-if : ∀ v q → v ≼ q → Policy.Visible (source q) (up v)
source-if v q (t , e) = up t , t , refl , cong up e

expected-only : ∀ v q → Policy.Visible (expectation q) (up v) → q ≼ v
expected-only v q (pt , eye , refl , e) with trans (sym (id-form (up v))) e
... | ()
expected-only v q (up t , _ , _ , e) = t , sym (un-up (trans (sym (id-form (up v))) e))

expected-if : ∀ v q → q ≼ v → Policy.Visible (expectation q) (up v)
expected-if v q (t , e) = up t , eye , refl , trans (id-form (up v)) (cong up (sym e))

point-visible : ∀ q → Policy.Visible (expectation q) pt
point-visible q = pt , eye , refl , refl

both-only : ∀ v q → Policy.Visible (separate q) (up v) → (v ≼ q) ⊎ (q ≼ v)
both-only v q ((pt , _) , _ , () , _)
both-only v q ((up s , pt) , _ , _ , e) = ⊥-elim (bad e)
  where
  bad : ¬ (up (v ∙ s) ≡ pt)
  bad ()
both-only v q ((up s , up t) , _ , _ , e) = common v q s t (un-up e)

both-if : ∀ v q → (v ≼ q) ⊎ (q ≼ v) → Policy.Visible (separate q) (up v)
both-if v q h with meet v q h
... | s , t , e = (up s , up t) , s , refl , cong up e

both-point : ∀ q → Policy.Visible (separate q) pt
both-point q = (up eye , pt) , eye , refl , refl
