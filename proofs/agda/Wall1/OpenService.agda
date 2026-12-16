{-# OPTIONS --safe --without-K #-}

-- Quantify over ACCEPTANCE RELATIONS. No resource bound on a checker,
-- syntax for its algorithm, decidability, uniqueness of answers, or
-- choice of a natural implementation is a premise of this obstruction.
module Wall1.OpenService where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Agda.Primitive using (Level)
open import LawV2.SelfContainmentGenerativity using
  (Fin; fzero; fsuc; _×_; _,_; ¬_; ⊥; cong; trans; sym)
open import Wall1.OpenNormalization
import Wall1.FixedNeutral as F
import Wall1.FixedExpression as E

-- The public arguments are one late binary premise, n earlier binary
-- premises and one mark. A datum of type Unit can occupy a premise by
-- ignoring its two arguments. There is no private receiver argument.
test : ∀ {n} → E.Data n → Body zero → Sub (suc n) zero
test d b = images z (λ { fzero → b ; (fsuc i) → d i })

private
  same-run : ∀ {n} (e : Term (suc n)) d b → sub (test d b) e ≡ E.run e d b
  same-run star d b = refl
  same-run z d b = refl
  same-run (R p q) d b rewrite same-run p d b | same-run q d b = refl
  same-run (ask fzero p q) d b rewrite same-run p d b | same-run q d b = refl
  same-run (ask (fsuc i) p q) d b rewrite same-run p d b | same-run q d b = refl

plain tagged : Body zero
plain = body (F.plain {1}) fzero
tagged = body (F.tagged {1}) fzero

-- A generic judgment accepts *some* output in its open context. Each
-- accepted generic output can be specialized. Even if the checker can
-- also accept many other outputs, every accepted answer must be sound
-- on the two actual uses. The entire proof needs just those instances.
module Any {n : Nat} {ℓ : Level}
           (Accept : ∀ {m} → Sub (suc n) m → Term m → Set ℓ)
           (send : Term 1 → E.Data n) where

  Generic : Set ℓ
  Generic = Σ (Term (suc n)) (Accept identity)

  Instances : Set ℓ
  Instances = ∀ e → Accept identity e → ∀ p →
              Σ (Accept (test (send p) plain) (sub (test (send p) plain) e)) λ _ →
                 Accept (test (send p) tagged) (sub (test (send p) tagged) e)

  Correct : Set ℓ
  Correct = ∀ p →
    Σ (∀ r → Accept (test (send p) plain) r → r ≈ sub F.plain p) λ _ →
      (∀ r → Accept (test (send p) tagged) r → r ≈ sub F.tagged p)

  impossible : Instances → Correct → Generic → ⊥
  impossible inst right (e , ok) = E.fails e (send p)
    (join (back (identical (same-run e (send p) plain)))
          (fst (right p) _ (fst (inst e ok p))) ,
     join (back (identical (same-run e (send p) tagged)))
          (snd (right p) _ (snd (inst e ok p))))
    where p = E.challenge e

-- A sharp control with exactly the same request format. The two early
-- premises return the two precomputed answers on dummy arguments.
-- The operational branch inspects one normalized reply. Its adequacy
-- proof uses a restriction on inputs, never a test identifier.
module Restricted where
  import Wall1.ProbeBranch as B
  open import Agda.Builtin.Bool using (false; true)

  send : Term 1 → E.Data 2
  send t fzero = embed (sub F.plain t)
  send t (fsuc fzero) = embed (sub F.tagged t)

  sample : ∀ {m} → Sub 3 m → Fin 3 → Term m
  sample σ i = sub σ (ask i star star)

  key left right : ∀ {m} → Sub 3 m → Term m
  key σ = sample σ fzero
  left σ = sample σ (fsuc fzero)
  right σ = sample σ (fsuc (fsuc fzero))

  Allowed : ∀ {m} → Sub 3 m → Set
  Allowed σ = B.Generated (key σ) (left σ) (right σ)

  answer : ∀ {m} → Sub 3 m → Term m
  answer σ = B.decode (key σ) (left σ) (right σ)

  Accept : ∀ {m} → Sub 3 m → Term m → Set
  Accept σ r = Allowed σ × (r ≈ answer σ)

  module Contract = Any Accept send

  total : ∀ {m} (σ : Sub 3 m) → Allowed σ → Σ (Term m) (Accept σ)
  total σ h = answer σ , h , same

  unique : ∀ {m} (σ : Sub 3 m) r s → Accept σ r → Accept σ s → r ≈ s
  unique σ r s (_ , h) (_ , k) = join h (back k)

  component : ∀ {m n} (σ : Sub 3 m) (τ : Sub m n) i →
              sub τ (sample σ i) ≡ sample (compose σ τ) i
  component σ τ i = composes σ τ (ask i star star)

  -- Every accepted answer remains accepted under every further map,
  -- including maps that make the two keys indistinguishable.
  closed : ∀ {m n} (σ : Sub 3 m) (τ : Sub m n) r →
           Accept σ r → Accept (compose σ τ) (sub τ r)
  closed σ τ r (h , ok) with B.reindex τ h | B.stable τ h
  ... | grant | law rewrite component σ τ fzero | component σ τ (fsuc fzero)
                          | component σ τ (fsuc (fsuc fzero)) =
      grant , join (along τ ok) law

  -- Identity reindexing is literal on every component sampled here.
  instance-law : ∀ e → Accept identity e → ∀ {m} (σ : Sub 3 m) → Accept σ (sub σ e)
  instance-law e (h , ok) σ = B.reindex σ h , join (along σ ok) (B.stable σ h)

  instances : Contract.Instances
  instances e h p = instance-law e h _ , instance-law e h _

  first-ok : ∀ p → Allowed (test (send p) plain)
  first-ok p = B.instance-of identity false (left σ) (right σ)
    (identical (sym (unchanged B.keyPlain)))
    (identical (sym (unchanged (left σ)))) (identical (sym (unchanged (right σ))))
    where σ = test (send p) plain

  second-ok : ∀ p → Allowed (test (send p) tagged)
  second-ok p = B.instance-of identity true (left σ) (right σ)
    (identical (sym (unchanged B.keyTagged)))
    (identical (sym (unchanged (left σ)))) (identical (sym (unchanged (right σ))))
    where σ = test (send p) tagged

  correct : Contract.Correct
  correct p = (λ r → λ { (_ , e) → join e (identical (embedded (sub F.plain p) star star)) }) ,
              (λ r → λ { (_ , e) → join e (identical (embedded (sub F.tagged p) star star)) })

  no-generic : ¬ Contract.Generic
  no-generic = Contract.impossible instances correct

  missing : ¬ Allowed identity
  missing h = no-generic (total identity h)
