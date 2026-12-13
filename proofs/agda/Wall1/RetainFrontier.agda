{-# OPTIONS --safe --without-K #-}

module Wall1.RetainFrontier where

open import Agda.Builtin.List using (List)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.SelfContainmentGenerativity
  using (⊥; ⊥-elim; ¬_; _×_; _,_; inl; inr; cong; sym; Iso)
open import Wall1.Marginal using (Dec; Member; minimal; never-self; dominates-trans; exists?)
open import Wall1.TwoRegimes using (Agenda; Survey; Cone; module Select)
open import Wall1.OriginSites using (module Residual)
open import Wall1.Reconciliation using (identity)

-- A gain-monotone diagnostic can also ask about the FIRST creation
-- of a carrier. No pair of pre-existing states is needed for this part.
module Filter {H : Agenda} (s : Survey H) (c : Cone H)
              (ok : Survey.Complete s) (clear : Agenda.Clear H)
              (Exposes : Cone.X c → Set)
              (upward : ∀ {a b} → Select.Better s c b a → Exposes a → Exposes b) where
  open Cone c
  open Select s c
  module Finite (xs : List X) (cover : ∀ x → Member x xs)
                (prime? : ∀ x → Dec (PrimeBase x))
                (better? : ∀ a b → Dec (Better a b))
                (seen? : ∀ x → Dec (Exposes x)) where
    Good : X → Set
    Good x = PrimeBase x × Exposes x

    good? : ∀ x → Dec (Good x)
    good? x with prime? x | seen? x
    ... | inl a | inl b = inl (a , b)
    ... | inr n | _ = inr (λ p → n (_×_.proj₁ p))
    ... | inl _ | inr n = inr (λ p → n (_×_.proj₂ p))

    -- One prime with a separating test suffices for existential
    -- eligibility. Pareto improvement can never eliminate all of them.
    possible : Σ X Good → Σ X (λ x → Eligible x × Exposes x)
    possible g with minimal Better Good
      (λ x → λ { (_ , p) → never-self (delta x) (burden x) p })
      (λ _ _ _ → λ { (_ , p) (_ , q) → clear , dominates-trans p q })
      better? good? xs cover g
    ... | x , (p , e) , best =
      x , admit ok p (λ b pb d → best b d (pb , upward d e)) , e

    necessary : Σ X (λ x → Eligible x × Exposes x) → Σ X Good
    necessary (x , a , e) = x , Eligible.prime-base a , e

    -- Exact criterion for ALL choices, including ties. Pair with
    -- possible to exclude vacuous truth at a certified halt.
    CoverBlind = ∀ x → PrimeBase x → ¬ Exposes x →
                 Σ X (λ b → PrimeBase b × Better b x)

    Every = ∀ x → Eligible x → Exposes x

    force : CoverBlind → Every
    force coverBlind x a with seen? x
    ... | inl e = e
    ... | inr n with coverBlind x (Eligible.prime-base a) n
    ...   | b , p , d = ⊥-elim (Eligible.unbeaten a b p d)

    required : Every → CoverBlind
    required every x p n with exists? (λ b → PrimeBase b × Better b x) check xs cover
      where
      check : ∀ b → Dec (PrimeBase b × Better b x)
      check b with prime? b | better? b x
      ... | inl q | inl d = inl (q , d)
      ... | inr no | _ = inr (λ z → no (_×_.proj₁ z))
      ... | inl _ | inr no = inr (λ z → no (_×_.proj₂ z))
    ... | inl w = w
    ... | inr none = ⊥-elim (n (every x (admit ok p (λ b q d → none (b , q , d)))))

-- One fixed old record and a pair previously indistinguishable by all
-- executable tests. The meaning of a test stays fixed across proposals.
-- The selector never sees the two positions or the diagnostic below.
module Stage {H : Agenda} (s : Survey H) (c : Cone H)
             (ok : Survey.Complete s) (clear : Agenda.Clear H)
             {Y W V : Set} (r : Y → W) (y : Y) (h : Iso Y Y)
             (preserve : ∀ z → r (Iso.to h z) ≡ r z)
             (evaluate : Cone.Test c → Y → V)
             (old : ∀ t → Cone.before c t → evaluate t y ≡ evaluate t (Iso.to h y)) where
  open Cone c
  open Select s c
  z = Iso.to h y

  Separates : Test → Set
  Separates t = ¬ (evaluate t y ≡ evaluate t z)

  Exposes : X → Set
  Exposes x = Σ Test (λ t → after x t × Separates t)

  gain : ∀ x t → after x t → Separates t → delta x t
  gain x t run apart = run , λ p → apart (old t p)

  upward : ∀ {a b} → Better b a → Exposes a → Exposes b
  upward {a} (_ , (inc , _) , _) (t , run , apart) =
    t , _×_.proj₁ (inc t (gain a t run apart)) , apart

  -- The identity is the first alignment. Its competitors must actually
  -- remain licensed for this inference (the maximal policy here).
  module R = Residual identity r y
  module Chosen (x : X) (approved : Eligible x) (seen : Exposes x) where
    moved : ¬ (z ≡ y)
    moved p = clash seen p
      where
      clash : Exposes x → z ≡ y → ⊥
      clash (t , _ , apart) eq = apart (sym (cong (evaluate t) eq))

    motion : R.Motion
    motion = h , preserve , moved
    module Result = R.Persist.Outcome motion

    -- It is the very test made executable by this offer that tells
    -- the retained actions apart. No additional point-equality oracle.
    open R.Full.A using (Op)
    output : Op → V
    output m = evaluate (fst seen)
               (Iso.to (fst m) y)

    split : ¬ (output Result.meet ≡ output Result.apart)
    split = _×_.proj₂ (snd seen)

    new-test : delta x (fst seen)
    new-test = gain x _ (_×_.proj₁ (snd seen)) split

  module Finite = Filter.Finite s c ok clear Exposes upward
