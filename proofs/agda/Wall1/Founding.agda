{-# OPTIONS --safe --without-K #-}

module Wall1.Founding where

-- The one-constructor question. Before pattern matching is admitted the
-- owner is opaque. An implementation passing this boundary must commute
-- with arbitrary pointed interpretations. This is an explicit model
-- assumption, not a claim about every language declaring a singleton.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.SelfContainmentGenerativity using
  (⊥; ⊥-elim; ⊤; tt; ¬_; _×_; _,_; _⊎_; inl; inr; c-iface; accept-S0; disp-underivable)
open import Wall1.FirstStep using (Response; separating-family)
open import Wall1.TwoRegimes
open import Wall1.Marginal using (here)

-- A single small, necessary test for an old implementation: solve the
-- separation problem on the opaque pointed interpretation. Even the
-- use projection alone fails there.
OldTest : Set
OldTest = (x : Bool) → separating-family x

interpret : ((A : Set) (a : A) → Response A a) → OldTest
interpret f = Response.use (f Bool false) separating-family tt

impossible : ¬ OldTest
impossible a = a true

-- The free one-point algebra, with its linked computation.
data C : Set where
  point : C

repair : Response C point
Response.use repair P v point = v
Response.compute repair P v = refl

-- Small receipts. Each exported receipt interprets to an actual answer.
data Receipt : Set where
  computation : Receipt

answer : Receipt → Response C point
answer computation = repair

root : Agenda
root = record
  { Question = ⊤ ; kind = λ _ → c-iface
  ; Old = λ _ → OldTest
  ; Missing = λ _ → ¬ OldTest
  ; exclusive = λ _ a no → no a }

survey : Survey root
survey = record { listed = tt ∷ [] ; report = λ _ → disp-underivable impossible }

complete : Survey.Complete survey
complete = (λ { tt → here }) , (λ _ → tt)

-- Every proposal decomposes into a receipt bit and arbitrary extra
-- exports. Here the recipe is available as an isolated component.
-- Rules about new, unrelated carriers never inspect the old opaque owner.
module Portfolio (Extra : Set) (Test : Set)
                 (offers : Extra → Test → Set) where
  data Bundle : Set where
    single : Bundle
    other : Extra → Bundle
    padded : Extra → Bundle

  Head : Bundle → Set
  Head single = Receipt
  Head (other e) = OldTest
  Head (padded e) = Receipt

  Paid : Bundle → Bool → Set
  Paid single false = ⊤
  Paid single true = ⊥
  Paid (other e) false = ⊥
  Paid (other e) true = ⊤
  Paid (padded e) _ = ⊤

  old : (x : Bundle) → Head x → (∀ k → k ≡ false → ¬ Paid x k) → OldTest
  old single _ no = ⊥-elim (no false refl tt)
  old (other e) a _ = a
  old (padded e) _ no = ⊥-elim (no false refl tt)

  proposal : Bundle → Proposal root
  proposal x = record
    { Clause = Bool ; Paid = Paid x ; Admissible = ⊤
    ; Fills = λ _ → Head x ; Uses = λ _ k → k ≡ false
    ; unpaid = old x }

  Part : Bundle → Bundle → Set
  Part single (padded e) = ⊤
  Part (other d) (padded e) = d ≡ e
  Part _ _ = ⊥

  fresh : Bundle → Test → Set
  fresh single _ = ⊥
  fresh (other e) = offers e
  fresh (padded e) = offers e

  alternatives : Cone root
  alternatives = record
    { X = Bundle ; offer = proposal ; Part = Part
    ; Test = Test ; before = λ _ → ⊥ ; after = fresh
    ; weakening = λ _ _ → ⊥-elim ; burden = λ _ → 1
    ; Critical = λ _ _ → ⊤ }

  open Select survey alternatives

  admitted : Eligible single
  admitted = advance-debt complete
    (accept-S0 tt impossible tt (λ _ _ → computation)
       (λ { false p → tt , impossible , refl ; true () }))
    (λ { single () ; (other _) () ; (padded _) () })

  -- No choice of the new services or their open value can bypass this
  -- inherited question. Even the padded version has a smaller payment.
  forced : (x : Bundle) → Eligible x → x ≡ single
  forced single a = refl
  forced (other e) a with fst (_×_.proj₁ (Eligible.prime-base a))
  ... | settle l ok d = ⊥-elim (impossible (d tt impossible))
  ... | extend clear _ _ = ⊥-elim (impossible (clear tt))
  forced (padded e) a = ⊥-elim
    (_×_.proj₂ (Eligible.prime-base a) single tt
      (fst (_×_.proj₁ (Eligible.prime-base admitted))))

  module PaidRoot = Inherited single admitted (tt , impossible)

  -- The SAME receipt recovered by the successor census still computes.
  recover : (OldTest ⊎ Receipt) → Receipt
  recover (inl t) = ⊥-elim (impossible t)
  recover (inr r) = r

  reopened : Response C point
  reopened = answer (recover (PaidRoot.paid-clear tt))

  beta : (P : C → Set) (v : P point) → Response.use reopened P v point ≡ v
  beta P v = refl
