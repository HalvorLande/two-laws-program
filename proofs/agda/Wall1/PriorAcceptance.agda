{-# OPTIONS --safe --without-K #-}

-- Admission precedes delivery. The independent evidence d : Q(old)
-- is available to the later program, not silently read by admission.
-- Any portion available earlier belongs in the trusted view below.
module Wall1.PriorAcceptance where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero)
open import Agda.Builtin.Unit using (⊤; tt)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import LawV2.SelfContainmentGenerativity using
  (_×_; _,_; ¬_; sym; trans; cong)
open import Wall1.OpenNormalization hiding (necessary; sufficient)
open import Wall1.DirectedEvidence using (_↝_; then-do; cast; reindex; forward; cycle)
import Wall1.TerminalEvidence as E
import Wall1.ContextualReceipt as C
import Wall1.HandoffTest as H
import Wall1.SelectorReceiver as P
import Wall1.TransportAnchor as A
import Wall1.ProbeBranch as B
module V = C.Verification

private
  variable
    n : Nat
    p q : Term 1
    b : Body zero

-- The proposed endpoint is the output of the actual compiled plan.
proposed : Sub 1 n → Body zero → Term n
proposed σ b = P.terminal σ (C.prepare b)

One : Term 1 → Body zero → Sub 1 zero → Set
One p b σ = E.Delivers (sub (compose V.forget σ) p) (proposed (compose V.forget σ) b)

-- A single open direct program is forced by separate, unrelated
-- existence at every terminal request. Only one selected instance is used.
Open : Term 1 → Body zero → Set
Open p b = sub V.forget p ↝ sub V.forget (C.read b)

from-terminal : ∀ p b → (∀ σ → One p b σ) → Open p b
from-terminal p b h = H.lift-all p (C.read b) term
  where
  term : ∀ σ → H.Terminal p (C.read b) σ
  term σ = E.build (then-do (E.read {sub τ p} {proposed τ b} (h σ))
                            (cast (P.always (C.read b) τ)))
    where τ = compose V.forget σ

to-open : ∀ p b → Open p b → (τ : Sub 1 n) →
          sub (compose V.forget τ) p ↝ proposed (compose V.forget τ) b
to-open p b h τ = then-do (cast (identical (sym (composes V.forget τ p))))
  (then-do (reindex τ h)
   (cast (join (identical (composes V.forget τ (C.read b)))
               (back (P.always (C.read b) (compose V.forget τ))))))

-- A trusted view may include both a saved export and a later independent
-- request. More than one view may be possible for a given source.
module Views {D : Set} (Seen : Term 1 → D → Set) where
  Separates : Set
  Separates = ∀ p q d → Seen p d → Seen q d → V.residual p ≡ V.residual q

  module Rule (Accept : D → Body zero → Set) where
    Honest : Set
    Honest = ∀ p d → Seen p d → Accept d (C.code p)

    -- No fixed variable, extensional equality, coherence, or particular
    -- proof required. Even existence of SOME checked direct expression
    -- at just this one terminal request gives the information bound.
    Weak : Set
    Weak = ∀ p d b → Seen p d → Accept d b →
           E.Delivers (sub V.probe p) (proposed V.probe b)

    Complete : Set
    Complete = ∀ p d b → Seen p d → Accept d b → ∀ σ → One p b σ

    crossed : Honest → Weak → ∀ p q d → Seen p d → Seen q d →
              sub V.probe p ↝ sub V.probe q
    crossed honest weak p q d x y =
      then-do (E.read {sub V.probe p} {proposed V.probe (C.code q)}
                 (weak p d (C.code q) x (honest q d y)))
              (cast (C.correct {b = C.code {zero} q} {q} (C.issued q) V.probe))

    necessary : Honest → Weak → Separates
    necessary h w p q d x y = V.reflects p q
      (cycle (crossed h w p q d x y) (crossed h w q p d y x))

    -- Greatest safe relation if admission has to cover all terminal
    -- requests. This need not require a unique decoded source per view.
    pointwise : Complete → ∀ d b → Accept d b → ∀ p → Seen p d → Open p b
    pointwise h d b a p seen = from-terminal p b (h p d b seen a)

  -- An explicit witness to sufficiency at the level of relations.
  -- The old state is an existential, not an extra trusted argument.
  -- A decision procedure on arbitrary Seen is not assumed.
  Match : D → Body zero → Set
  Match d b = Σ (Term 1) λ q → Seen q d × V.Check (V.residual q) b

  module Matches = Rule Match

  honest : Matches.Honest
  honest p d seen = p , seen , V.honest p

  fixed : Separates → ∀ p d b → Seen p d → Match d b → (σ : Sub 1 zero) →
          E.Fixed (sub (compose V.forget σ) p) (proposed (compose V.forget σ) b)
  fixed sep p d b seen (q , h , ok) σ = E.fixed-if
    (join (V.covers p q (sep p q d seen h) σ) (back (V.accept q b ok σ)))

  sufficient : Separates → Matches.Complete
  sufficient sep p d b x a σ with fixed sep p d b x a σ
  ... | e , c , _ = e , c

  -- Accept the largest possible set of proposals, allowing the
  -- evidence to change. For an inhabited view this amounts to pruning
  -- at every possible original index, not guessing its identifier.
  Maximal : D → Body zero → Set
  Maximal d b = ∀ p → Seen p d → Open p b

  module Any = Rule Maximal

  covers : Any.Complete
  covers p d b x a σ = E.build (to-open p b (a p x) σ)

  accepts : Separates → Any.Honest
  accepts sep q d y p x = from-terminal p (C.code q)
    (sufficient sep p d (C.code q) x (honest q d y))

-- Concrete instances. A fixed public world contributes no source
-- information at admission. The full raw transport goal contributes
-- enough, and an explicit checker may ignore the surplus spelling.
World : Term 1 → ⊤ → Set
World _ _ = ⊤

module Empty = Views World

no-world : ¬ Empty.Separates
no-world sep = V.separates (sep star B.probe tt tt tt)

Anchored : Term 1 → A.Goal → Set
Anchored p g = A.After.goal p ≡ g

module Goal = Views Anchored

separate : Goal.Separates
separate p q g h j = cong nf (A.After.reflects p q (trans h (sym j)))

-- No existential search needed here. Recover the key directly.
module Given = Goal.Rule (λ g b → V.Check (A.After.key g) b)

ready : Given.Honest
ready p .(A.After.goal p) refl =
  trans (V.honest p) (sym (A.After.supplies p))

works : Given.Complete
works p .(A.After.goal p) b refl h σ =
  E.build (cast (back (V.accept p b (A.After.semantic p b h) σ)))

-- Direction matters. The largest admissible evidence-only checker
-- can pass a body with a provably wrong Unit answer.
more : Open star (C.code B.probe)
more = forward _

different : ¬ V.Check (V.residual star) (C.code B.probe)
different e = V.separates (trans (sym e) (V.honest B.probe))
