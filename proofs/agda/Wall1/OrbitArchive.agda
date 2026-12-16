{-# OPTIONS --safe --without-K #-}

-- Uniform delivery of open programs. The old carrier may have arbitrary
-- encoders and decoders for each arity, but it has a single capacity
-- bound across arities. The new carrier is first-order finite syntax
-- of unbounded size. Admission of the new carrier is a separate choice.
module Wall1.OrbitArchive where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (_,_)
open import LawV2.SelfContainmentGenerativity
  using (_×_; _,_; ¬_; ⊤; tt; ⊥; ⊥-elim; Injective; Fin; sym; trans; cong;
         ActivationKind; c-ctx; c-iface; LiveCL5Debt; live-cl5; AcceptS0; accept-S0)
open import Wall1.OriginCallback using (Delayed)
open import Wall1.TwoRegimes using (Agenda; Proposal)
open import Wall1.RetainFour using (Word; stop; add; prior)
open import Wall1.OrbitDebt using
  (Input; answer; append; Summary; summarize; respond; summary-correct)
open import Wall1.OrbitControl using
  (Env; lookup; Program; idle; Q; G; gate; _then_; specialize; request;
   restrict; no-fixed-store)

-- The sender alone sees the program. At delivery the receiver supplies
-- bindings, an input and any remaining word. In particular, it may use
-- the single further call which reveals a conditional flip.
complete : ∀ {n} → Program n → Env n × Input × Word → Bool
complete p (x , (i , w)) = answer i (specialize p x w)

Archive : Set → Set
Archive C = ∀ n → Delayed (complete {n}) C

private
  one-step : ∀ {n C} → Delayed (complete {n}) C → Delayed (request {n}) C
  one-step d = record
    { send = send ; run = λ c → λ { (x , i) → run c (x , (i , add stop)) }
    ; law = λ p → λ { (x , i) → law p (x , (i , add stop)) } }
    where open Delayed d

-- This rules out *every* representation admitting the fixed bound.
too-small : ∀ {k C} (code : C → Fin k) → Injective code → ¬ Archive C
too-small {k} code inj d = no-fixed-store code inj (restrict (one-step (d k)))

-- One syntax serves all arities. Matching a leaf early ignores surplus
-- inputs, while a branch at zero uses its leftmost leaf. Neither default
-- is needed on images of send. No field stores a function.
data Tree : Set where
  leaf : Summary → Tree
  split : Tree → Tree → Tree

private
  leftmost : Tree → Summary
  leftmost (leaf a) = a
  leftmost (split l _) = leftmost l

  lookup-tree : ∀ n → Tree → Env n → Summary
  lookup-tree zero t _ = leftmost t
  lookup-tree (suc n) (leaf a) _ = a
  lookup-tree (suc n) (split l _) (false , x) = lookup-tree n l x
  lookup-tree (suc n) (split _ r) (true  , x) = lookup-tree n r x

  build : ∀ n → (Env n → Summary) → Tree
  build zero f = leaf (f tt)
  build (suc n) f = split (build n (λ x → f (false , x))) (build n (λ x → f (true , x)))

  works : ∀ n f x → lookup-tree n (build n f) x ≡ f x
  works zero f tt = refl
  works (suc n) f (false , x) = works n (λ u → f (false , u)) x
  works (suc n) f (true  , x) = works n (λ u → f (true , u)) x

  compose : ∀ {n} (p : Program n) x u v →
            append (specialize p x u) v ≡ specialize p x (append u v)
  compose idle x u v = refl
  compose G x u v = refl
  compose Q x u v = refl
  compose (gate i) x u v with lookup i x
  ... | false = refl
  ... | true = refl
  compose (p then r) x u v = trans (compose p x (specialize r x u) v)
    (cong (specialize p x) (compose r x u v))

freeze : ∀ {n} → Program n → Tree
freeze {n} p = build n (λ x → summarize (specialize p x stop))

deliver : ∀ n → Tree → Env n × Input × Word → Bool
deliver n c (x , (i , w)) = respond (lookup-tree n c x) w i

exact : ∀ {n} (p : Program n) args → deliver n (freeze p) args ≡ complete p args
exact {n} p (x , (i , w)) = trans
  (cong (λ a → respond a w i) (works n (λ y → summarize (specialize p y stop)) x))
  (trans (summary-correct (specialize p x stop) w i)
         (cong (answer i) (compose p x stop w)))

ready : Archive Tree
ready n = record { send = freeze ; run = deliver n ; law = exact }

-- A controlled comparison. Register exactly this exercise, and take
-- the whole first-order archive service as one admissible paid clause.
-- The same evidence of exercise, impossibility and payment leaves
-- provenance open. The two runs differ only in their activation kind.
module Boundary {k C} (code : C → Fin k) (inj : Injective code) where
  data Fill : Set where
    old : Archive C → Fill
    install : Archive Tree → Fill

  uses : Fill → ⊤ → Set
  uses (old _) _ = ⊥
  uses (install _) _ = ⊤

  module Register (kind : ActivationKind) where
    ledger : Agenda
    ledger = record
      { Question = ⊤ ; kind = λ _ → kind ; Old = λ _ → Archive C
      ; Missing = λ _ → ¬ Archive C ; exclusive = λ _ d no → no d }

    proposal : Proposal ledger
    proposal = record
      { Clause = ⊤ ; Paid = λ _ → ⊤ ; Admissible = Archive Tree
      ; Fills = λ _ → Fill ; Uses = uses
      ; unpaid = λ { (old d) _ → d ; (install _) no → ⊥-elim (no tt tt tt) } }

    accepted : AcceptS0 (Proposal.guard proposal)
    accepted = accept-S0 tt (too-small code inj) ready (λ _ _ → install ready)
                         (λ _ _ → tt , too-small code inj , tt)

  contextual : LiveCL5Debt (Proposal.guard (Register.proposal c-ctx))
  contextual = live-cl5 tt refl (too-small code inj)

  local : ¬ LiveCL5Debt (Proposal.guard (Register.proposal c-iface))
  local (live-cl5 _ () _)

-- If the very same syntax and evaluator are already admitted, this
-- exercise is paid for either classification.
module Available (kind : ActivationKind) where
  ledger : Agenda
  ledger = record
    { Question = ⊤ ; kind = λ _ → kind ; Old = λ _ → Archive Tree
    ; Missing = λ _ → ¬ Archive Tree ; exclusive = λ _ d no → no d }

  clear : Agenda.Clear ledger
  clear _ = ready

  no-debt : ∀ p → ¬ LiveCL5Debt (Proposal.guard {ledger} p)
  no-debt p (live-cl5 _ _ missing) = missing ready

-- The tree above consumes actual bits. If the bindings are callable
-- commands and the reader cannot inspect them, send coefficients and
-- two sign tables instead. Re-synthesize one word BEFORE binding any
-- port. Interpreting the word uses just composition and the ports.
module Opaque where
  open import Wall1.OrbitControl using (Table; tabulate; value; computes; act; sound)
  open import Wall1.OrbitProfiles using
    (Affine; Profile; profile; apply; recognize; recognizes; synthesize; synthesizes)
  open import Wall1.OrbitVariables using (module Ports; module Simulation)
  open import Wall1.OrbitDebt using (save; eval; compile; at)
  open import Wall1.RetainFour using (Command; module Rule)

  Packed : Nat → Set
  Packed n = Affine n × (Table n × Table n)

  pack : ∀ {n} → Profile n → Packed n
  pack (profile k p s) = k , (tabulate p , tabulate s)

  unpack : ∀ {n} → Packed n → Profile n
  unpack (k , (p , s)) = profile k (value p) (value s)

  lossless : ∀ {n} (f : Profile n) x t → apply (unpack (pack f)) x t ≡ apply f x t
  lossless (profile k p s) x t rewrite computes p x | computes s x = refl

  restore : ∀ {n} → Program n → Program n
  restore p = synthesize (unpack (pack (recognize p)))

  faithful : ∀ {n} (p : Program n) x t → act (restore p) x t ≡ act p x t
  faithful p x t = trans (synthesizes (unpack (pack (recognize p))) x t)
    (trans (lossless (recognize p) x t) (recognizes p x t))

  module Check (g : Command) (ok : Rule.Eligible g) where
    open Ports g ok
    open Simulation g ok

    -- b and x describe the bindings to the verifier only. The program
    -- restore p does not depend on either, or on the later suffix.
    correct : ∀ {n} (p : Program n) b x z w →
              reply (restore p) b x z w ≡ reply p b x z w
    correct p b x z w = replies (restore p) p w fixed b x z
      where
      fixed : ∀ y u → reply (restore p) false y u w ≡ reply p false y u w
      fixed y u =
        trans (agrees (restore p) y u w)
          (trans (sound (restore p) y i w)
            (trans (cong (eval (compile w)) (faithful p y (save i)))
              (trans (sym (sound p y i w)) (sym (agrees p y u w)))))
        where i = at g ok u
