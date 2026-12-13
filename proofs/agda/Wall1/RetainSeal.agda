{-# OPTIONS --safe --without-K #-}

module Wall1.RetainSeal where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.SelfContainmentGenerativity
  using (⊥; ¬_; ⊤; tt; _×_; _,_; cong; trans; sym; subst; c-iface)
open import Wall1.TwoRegimes using (Agenda)
open import Wall1.OriginHandoff using (module Controls)

-- I includes exactly the admitted requests whose earlier identity must
-- still be honoured. C includes ALL issuer-dependent surviving data.
-- A decoder can use a later independent test, but cannot consult I.
module Seal {I C T O : Set} (save : I → C) (answer : I → T → O) where
  Exact : (C → T → O) → Set
  Exact d = ∀ i t → d (save i) t ≡ answer i t
  Replay = Σ (C → T → O) Exact
  Descends = ∀ i j → save i ≡ save j → ∀ t → answer i t ≡ answer j t

  necessary : Replay → Descends
  necessary (d , ok) i j e t =
    trans (sym (ok i t)) (trans (cong (λ c → d c t) e) (ok j t))

  -- Only a sufficient construction with supplied representatives.
  -- No choice principle for arbitrary set quotients.
  sufficient : (rep : C → I) → (∀ i → save (rep (save i)) ≡ save i) →
               Descends → Replay
  sufficient rep law stable = (λ c → answer (rep c)) ,
                              λ i → stable (rep (save i)) i (law i)

  -- Later re-encoding, even with the full test as an input, cannot
  -- reconstruct an erased distinction without further correlated data.
  repair : {D : Set} (upgrade : C → T → D) (observe : D → O) →
           (∀ i t → observe (upgrade (save i) t) ≡ answer i t) → Replay
  repair upgrade observe ok = (λ c t → observe (upgrade c t)) , ok

  module Collision (p q : I) (lost : save p ≡ save q) (t : T)
                   (apart : ¬ (answer p t ≡ answer q t)) where
    impossible : ¬ Replay
    impossible r = apart (necessary r p q lost t)

    -- If the old identification is structural, a faithful extension
    -- respecting it and delivering this readout is inconsistent.
    no-extension : {Y : Set} (embed : I → Y) (read : Y → O) →
                   (∀ i j → save i ≡ save j → embed i ≡ embed j) →
                   (∀ i → read (embed i) ≡ answer i t) → ⊥
    no-extension embed read keep ok = apart (trans (sym (ok p))
      (trans (cong read (keep p q lost)) (ok q)))

-- Routes are represented by their action on the payload. The chosen
-- test can be new while the individual actions stay available.
module Use {I C Y T O : Set} (save : I → C) (run : C → Y → Y)
           (action : I → Y → Y) (exact : ∀ i y → run (save i) y ≡ action i y)
           (read : T → Y → O) (x : Y) where
  result : I → T → O
  result i t = read t (action i x)

  module R = Seal save result

  -- If application and cut are licensed, this question is already
  -- paid when the reader is installed. A distinction can be new
  -- without leaving any live debt for delivering it.
  paid : R.Replay
  paid = (λ c t → read t (run c x)) , λ i t → cong (read t) (exact i x)

  -- One-question ledger only after the host licenses this question.
  -- Old is an explicit executable composite in this small calculus.
  ledger : Agenda
  ledger = record
    { Question = ⊤ ; kind = λ _ → c-iface ; Old = λ _ → R.Replay
    ; Missing = λ _ → ¬ R.Replay ; exclusive = λ _ ok no → no ok }

  clear : Agenda.Clear ledger
  clear _ = paid

  no-debt : ¬ Agenda.Live ledger
  no-debt live = Agenda.disjoint ledger live clear

-- V22 model. Fixed direction and a common initial payload. Both
-- handles are admissible. p is identity, q flips the hidden bit.
module Archived where
  open Controls using (flip; twice)
  open _×_ using (proj₁; proj₂)
  State = Bool × Bool
  data Handle : Set where p q : Handle

  forward : Handle → State → State
  forward p z = z
  forward q (v , h) = v , flip h

  start : State
  start = true , true

  swap : State → State
  swap (v , h) = h , v

  old = proj₁ {Bool} {Bool}
  later : State → Bool
  later z = old (swap z)

  identical : ∀ z → old (forward p z) ≡ old (forward q z)
  identical _ = refl

  different : ∀ z → ¬ (later (forward p z) ≡ later (forward q z))
  different (_ , true) ()
  different (_ , false) ()

  result : Handle → ⊤ → Bool
  result i _ = later (forward i start)
  coarse : Handle → Bool
  coarse i = old (forward i start)

  module Thin = Seal coarse result
  module Lost = Thin.Collision p q refl tt (different start)

  -- A full witness and one ordinary action bit agree on the new test.
  module Full = Use (λ i → i) forward forward (λ _ _ → refl) (λ (_ : ⊤) → later) start
  parity : Handle → Bool
  parity p = false
  parity q = true
  execute : Bool → State → State
  execute false = forward p
  execute true = forward q
  ok : ∀ i z → execute (parity i) z ≡ forward i z
  ok p z = refl
  ok q z = refl
  module Bit = Use parity execute forward ok (λ (_ : ⊤) → later) start

  -- For any code satisfying the same fixed port, the parity bit can
  -- itself be recovered. No other route information is needed here.
  least : {C : Set} (save : Handle → C) → Seal.Replay save result →
          Σ (C → Bool) (λ get → ∀ i → get (save i) ≡ parity i)
  least save (d , law) = (λ c → flip (d c tt)) ,
    λ { p → cong flip (law p tt) ; q → cong flip (law q tt) }

  -- Storing just the current answer plus a live independent input
  -- would also suffice IF the sender can still supply the missing bit.
  -- That is a different total surviving record.
  side : Handle → Bool × Bool
  side i = coarse i , parity i
  recovered : Seal.Replay side result
  recovered = (λ c _ → later (execute (proj₂ c) start)) ,
              λ i _ → cong later (ok i start)
