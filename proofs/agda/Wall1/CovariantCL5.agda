{-# OPTIONS --safe --without-K #-}

module Wall1.CovariantCL5 where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Agda.Builtin.List using ([]; _∷_)
open import LawV2.SelfContainmentGenerativity
  using (⊥; ⊥-elim; ⊤; tt; ¬_; _×_; _,_; _⊎_; inl; cong; sym; trans; Fin
        ; ActivationKind; c-ctx; c-iface; pol-right; disp-underivable
        ; LiveCL5Debt; live-cl5; AcceptS0; accept-S0)
open import LawV2.ContextualInternalizationAndCensus
  using (compile-essential-op; essential-op; ctx-obligation; polarity-equation-ports)
open import Wall1.TwoRegimes using (Agenda; Proposal; Survey; Cone; module Select; module ReturnToOpen)
open import Wall1.Marginal using (here)
open import Wall1.RetainFour using
  (Command; c; module Rule; Test; t0011; t1100; t0101; t1010; t1001; t0110; read; after)
open import Wall1.CovariantCapacity using (module Chosen)

-- Compiler controls. The flags themselves need verified public provenance.
-- Even granting genericity and absence, no polarity yields no port.
none : ∀ i d b m → compile-essential-op (essential-op i d b false false m) ≡ []
none i d false false = refl
none i d false true = refl
none i d true false = refl
none i d true true = refl

positive : ∀ i d → compile-essential-op (essential-op i d true false true true)
         ≡ ctx-obligation i pol-right (polarity-equation-ports pol-right) ∷ []
positive i d = refl

module Following (g : Command) (won : Rule.Eligible g) where
  open Chosen g won

  -- Even ranging over all proposals on this actual one-question ledger,
  -- there is no live debt. An expanded agenda would be a new premise.
  delivered : ∀ (p : Proposal Recorded.ledger) → ¬ LiveCL5Debt (Proposal.guard p)
  delivered p (live-cl5 q k u) = u (Recorded.clear q)

  -- Stronger request: represent all executable rows with a parameter
  -- handed off before the state. Extensional codes have unique names.
  record Service (C : Set) : Set where
    field
      codes : Codes C
    open Codes codes
    field
      separate : ∀ {x y} → (∀ z → eval x z ≡ eval y z) → x ≡ y

  distinct : ∀ {t s} → (∀ z → read t z ≡ read s z) → t ≡ s
  distinct {t} {s} same = trans (sym (name t)) (trans (cong row id-eq) (name s))
    where
    id-eq : identify (read t) ≡ identify (read s)
    id-eq rewrite same (false , false) | same (false , true) | same (true , false) = refl

  ready : Service Test
  ready = record { codes = six ; separate = distinct }

  -- In particular a pre-existing six-slot table with the relevant
  -- operations also meets the extensional contract.
  six-table : Service (Fin 6)
  six-table = record
    { codes = tabulate (λ i → i) (λ i → i) (λ _ → refl)
    ; separate = λ {i} {j} same →
        trans (sym (round i)) (trans (cong (λ t → identify (read t))
          (distinct {row i} {row j} same)) (round j)) }

  -- Restricted to the specified rows. No function extensionality or
  -- full dependent right adjoint is used to show pointwise uniqueness.
  module Parameter {C : Set} (s : Service C) where
    open Service s
    open Codes codes
    curry : ∀ {Γ : Set} (t : Γ → Test) → (∀ a → after g (t a)) → Γ → C
    curry t w a = prepare (t a) (w a)

    beta : ∀ {Γ : Set} (t : Γ → Test) w a z → eval (curry t w a) z ≡ read (t a) z
    beta t w a = correct (t a) (w a)

    unique : ∀ {Γ : Set} (t : Γ → Test) w (f : Γ → C) →
             (∀ a z → eval (f a) z ≡ read (t a) z) → ∀ a → f a ≡ curry t w a
    unique t w f ok a = separate λ z → trans (ok a z) (sym (beta t w a z))

    natural : ∀ {Γ Δ : Set} (t : Γ → Test) w (r : Δ → Γ) b →
              curry t w (r b) ≡ curry (λ a → t (r a)) (λ a → w (r a)) b
    natural t w r b = refl

  -- Counterfactual registration. The admissible old carrier is Fin 4.
  -- The one new atomic declaration is the six-row interface with its
  -- evaluator. The kind is deliberately an external variable.
  missing : ¬ Service (Fin 4)
  missing p = no-four (Service.codes p)

  data Fill : Set where
    reuse : Service (Fin 4) → Fill
    install : Service Test → Fill

  Uses : Fill → ⊤ → Set
  Uses (reuse _) _ = ⊥
  Uses (install _) _ = ⊤

  module Register (k : ActivationKind) where
    ledger : Agenda
    ledger = record
      { Question = ⊤ ; kind = λ _ → k ; Old = λ _ → Service (Fin 4)
      ; Missing = λ _ → ¬ Service (Fin 4) ; exclusive = λ _ p no → no p }

    proposal : Proposal ledger
    proposal = record
      { Clause = ⊤ ; Paid = λ _ → ⊤ ; Admissible = Service Test
      ; Fills = λ _ → Fill ; Uses = Uses
      ; unpaid = λ { (reuse p) _ → p ; (install _) no → ⊥-elim (no tt tt tt) } }

    survey : Survey ledger
    survey = record { listed = tt ∷ [] ; report = λ _ → disp-underivable missing }

    cone : Cone ledger
    cone = record
      { X = ⊤ ; offer = λ _ → proposal ; Part = λ _ _ → ⊥
      ; Test = ⊥ ; before = λ _ → ⊥ ; after = λ _ _ → ⊥
      ; weakening = λ _ _ z → z ; burden = λ _ → 1 ; Critical = λ _ _ → ⊥ }

    module Step = Select survey cone
    accept : AcceptS0 (Proposal.guard proposal)
    accept = accept-S0 tt missing ready (λ _ _ → install ready) (λ _ _ → tt , missing , tt)

    selected : Step.Eligible tt
    selected = Step.advance-debt ((λ { tt → here }) , (λ _ → tt)) accept (λ _ ())

    module Next = Step.Inherited tt selected (tt , missing)
    clear : Agenda.Clear Next.successor
    clear = Next.paid-clear

    complete : Survey.Complete Next.successor-report
    complete = Next.successor-complete

  -- Identical exercise, capacity, payment and selection in both runs.
  -- S0 cannot recover the provenance of the classification from those.
  as-context : LiveCL5Debt (Proposal.guard (Register.proposal c-ctx))
  as-context = live-cl5 tt refl missing

  as-interface : ¬ LiveCL5Debt (Proposal.guard (Register.proposal c-iface))
  as-interface (live-cl5 _ () _)

-- Cross-check the proposed transition. When both coordinates are public
-- and arbitrary finite cases may be nested, every balanced reader is
-- already present. The same selector then certifies a relative halt.
module PublicCases where
  open import Wall1.RetainSeal using (module Archived)
  open Archived using (State)
  open ReturnToOpen.Next using (successor; successor-report; paid-clear; successor-complete)

  Table : Set → Set
  Table A = A × A × A × A

  lookup : ∀ {A} → Table A → State → A
  lookup (a , b , c′ , d) (false , false) = a
  lookup (a , b , c′ , d) (false , true) = b
  lookup (a , b , c′ , d) (true , false) = c′
  lookup (a , b , c′ , d) (true , true) = d

  entries : ∀ {A : Set} → (State → A) → Table A
  entries f = f (false , false) , f (false , true) , f (true , false) , f (true , true)

  computes : ∀ {A : Set} (f : State → A) z → lookup (entries f) z ≡ f z
  computes f (false , false) = refl
  computes f (false , true) = refl
  computes f (true , false) = refl
  computes f (true , true) = refl

  Already : Test → Set
  Already t = Σ (Table Bool) (λ k → ∀ z → lookup k z ≡ read t z)

  all : ∀ t → Already t
  all t = entries (read t) , computes (read t)

  expanded : Cone successor
  expanded = record c
    { before = Already ; after = λ g t → Already t ⊎ after g t
    ; weakening = λ g t k → inl k }

  module Open = Select successor-report expanded

  halt : Open.Halt
  halt = Open.halt successor-complete paid-clear λ g ok → no-gain (Open.when-clear paid-clear ok)
    where
    no-gain : ∀ {g} → ¬ Cone.Open expanded g
    no-gain ((t , _ , fresh) , _) = fresh (all t)

  -- Widths 3 and 6 need only D0, Unit and a binary table.
  F : Bool → Set
  F false = Bool
  F true = ⊤

  Three = Σ Bool F
  Six = Bool × Three

  decode : Six → Test
  decode (false , false , false) = t0011
  decode (false , false , true) = t1100
  decode (false , true , tt) = t0101
  decode (true , false , false) = t1010
  decode (true , false , true) = t1001
  decode (true , true , tt) = t0110

  encode : Test → Six
  encode t0011 = false , false , false
  encode t1100 = false , false , true
  encode t0101 = false , true , tt
  encode t1010 = true , false , false
  encode t1001 = true , false , true
  encode t0110 = true , true , tt

  back : ∀ t → decode (encode t) ≡ t
  back t0011 = refl
  back t1100 = refl
  back t0101 = refl
  back t1010 = refl
  back t1001 = refl
  back t0110 = refl

  forth : ∀ k → encode (decode k) ≡ k
  forth (false , false , false) = refl
  forth (false , false , true) = refl
  forth (false , true , tt) = refl
  forth (true , false , false) = refl
  forth (true , false , true) = refl
  forth (true , true , tt) = refl

  -- A reusable evaluator by nested cases, with no twenty-four-state
  -- product declaration and no function type in the object language.
  dispatch : Six → State → Bool
  dispatch k = lookup (entries (read (decode k)))

  module Replay (g : Command) (won : Rule.Eligible g) where
    open Following g won
    ok : ∀ k z → dispatch k z ≡ read (decode k) z
    ok k = computes (read (decode k))

    service : Service Six
    service = record
      { codes = record
        { eval = dispatch ; prepare = λ t _ → encode t
        ; correct = λ t _ z → trans (ok (encode t) z) (cong (λ u → read u z) (back t)) }
      ; separate = λ {i} {j} p → trans (sym (forth i))
        (trans (cong encode (distinct {decode i} {decode j} λ z →
          trans (sym (ok i z)) (trans (p z) (ok j z)))) (forth j)) }

