{-# OPTIONS --safe --without-K #-}

-- A semantic control on the comparison at a constructor. The two
-- indices distinguish possible values of the open observation U. A
-- motive includes its continuation off the point. This is a model
-- of the section and transport telescope, not a terminal object, a
-- model of every type former, or a change to the native receipt.
module Wall1.ReadoutModel where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; suc)
open import Agda.Builtin.Sigma using (Σ) renaming (_,_ to pack)
open import LawV2.SelfContainmentGenerativity
  using (⊥; ¬_; ⊥-elim; _×_; _,_; cong; sym; trans; Fin; fzero; fsuc; fzero≠fsuc; fin-zero-elim; Iso)
open import Wall1.ActionBare using (first; last; swap; twist; equivariant; involutive)

Bit = Fin 2

record Motive : Set where
  constructor family
  field
    code : Bit → Nat
    off : Fin (code first) → Fin (code last)
open Motive public

Method : Motive → Set
Method P = Fin (code P first)

use : (P : Motive) → Method P → (u : Bit) → Fin (code P u)
use P y fzero = y
use P y (fsuc fzero) = off P y

constructor-law : ∀ P y → use P y first ≡ y
constructor-law P y = refl

-- The off-point premise matters. Requiring Use on every external
-- coded family on these two indices would also include this one.
at-point : Bit → Nat
at-point fzero = 1
at-point (fsuc fzero) = 0

no-unrestricted-use : ¬ ((P : Bit → Nat) → Fin (P first) → ∀ i → Fin (P i))
no-unrestricted-use h = fin-zero-elim (h at-point fzero last)

-- At the comparison itself the predicate is unrestricted among all
-- finite-coded families on the method type, including empty fibres.
Action = (P : Motive) (y : Method P) (Q : Method P → Nat) →
         Fin (Q (use P y first)) → Fin (Q y)

-- The action can be indexed by the actual payload. Substitution in
-- surrounding parameters alone places no restriction on this choice.
reindex : (β : Action) {Γ Δ : Set} (σ : Δ → Γ) (P : Γ → Motive)
          (y : ∀ γ → Method (P γ)) (Q : ∀ γ → Method (P γ) → Nat)
          (d : ∀ γ → Fin (Q γ (y γ))) (δ : Δ) →
          (λ γ → β (P γ) (y γ) (Q γ) (d γ)) (σ δ)
            ≡ β (P (σ δ)) (y (σ δ)) (Q (σ δ)) (d (σ δ))
reindex _ _ _ _ _ _ _ = refl

-- Only these two fixed choices enter the readout client. The off-point
-- interpretation sends both seeds to last. It is shared by all tests.
A : Motive
A = family (λ _ → 2) (λ _ → last)

unit : Method A → Nat
unit _ = 2

reset : Bit → Bit
reset _ = first

-- Only an output value survives a query. The next method may depend
-- on the payload and on an earlier answer. All seeds and external
-- observations otherwise arise from fixed data and previous answers.
data Client : Set where
  fixed : Bit → Client
  combine : (Bit → Bit → Bit) → Client → Client → Client
  ask : (Bit → Bit → Bit) → Client → Client

single : Bit → Client
single u = ask (λ y _ → y) (fixed u)

module Test (β : Action) where
  move : Bit → Bit → Bit
  move y = β A y unit

  read : Bit → Bit
  read y = move y first

  selector : Bit → Bit → Bit
  selector x y = use A x (read y)

  -- Recover the reading at one fixed first argument.
  observe : ∀ y → selector first y ≡ read y
  observe y with read y
  ... | fzero = refl
  ... | fsuc fzero = refl

  Independent = ∀ y z → read y ≡ read z
  Ignores = ∀ x y z → selector x y ≡ selector x z

  ignores : Independent → Ignores
  ignores h x y z = cong (use A x) (h y z)

  independent : Ignores → Independent
  independent h y z = trans (sym (observe y)) (trans (h first y z) (observe z))

  Both = Σ Bit (λ y → ¬ (selector first y ≡ selector last y)) ×
         Σ Bit (λ x → ¬ (selector x first ≡ selector x last))

  essential : ¬ (read first ≡ read last) → Both
  essential h = left , pack first
    (λ e → h (trans (sym (observe first)) (trans e (observe last))))
    where
    choose : ∀ y → read y ≡ first → ¬ (selector first y ≡ selector last y)
    choose y eq rewrite eq = fzero≠fsuc

    left : Σ Bit (λ y → ¬ (selector first y ≡ selector last y))
    left with read first in p | read last in q
    ... | fzero | _ = pack first (choose first p)
    ... | fsuc fzero | fzero = pack last (choose last q)
    ... | fsuc fzero | fsuc fzero = ⊥-elim (h refl)

  detects : Both → ¬ (read first ≡ read last)
  detects (_ , pack x h) p = h (cong (use A x) p)

  -- One endomap of the single constant predicate is sufficient.
  -- Commuting with reset is exactly the point equation on this fibre.
  Resets = ∀ y d → move y (reset d) ≡ reset (move y d)
  Returns = ∀ y → read y ≡ first

  returns : Resets → Returns
  returns h y = h y first

  resets : Returns → Resets
  resets h y _ = h y

  constant : Returns → Independent
  constant h y z = trans (h y) (sym (h z))

  -- Commuting with just the swap gives an exact one-seed normal form.
  -- This commutation is implied by equivariance under fibre recoding.
  Swaps = ∀ y d → move y (swap d) ≡ swap (move y d)
  Same = ∀ y z d → move y d ≡ move z d
  Identity = ∀ y d → move y d ≡ d

  same : Swaps → Independent → Same
  same s h y z fzero = h y z
  same s h y z (fsuc fzero) = trans (s y first)
    (trans (cong swap (h y z)) (sym (s z first)))

  identity : Swaps → Resets → Identity
  identity s r y fzero = returns r y
  identity s r y (fsuc fzero) = trans (s y first) (cong swap (returns r y))

  -- Commutation with any re-labelling of the payload itself would
  -- be a distinct hypothesis. Only the payload swap is needed here.
  Payload = ∀ y → read (swap y) ≡ read y

  blind : Payload → Independent
  blind h fzero fzero = refl
  blind h (fsuc fzero) (fsuc fzero) = refl
  blind h fzero (fsuc fzero) = sym (h first)
  blind h (fsuc fzero) fzero = h first

  payload : Independent → Payload
  payload h y = h (swap y) y

  run : Client → Bit → Bit
  run (fixed x) y = x
  run (combine f a b) y = f (run a y) (run b y)
  run (ask m a) y = move (m y (run a y)) (run a y)

  Private = ∀ t y z → run t y ≡ run t z

  reuse : Same → Private
  reuse h (fixed _) _ _ = refl
  reuse h (combine f a b) y z rewrite reuse h a y z | reuse h b y z = refl
  reuse h (ask m a) y z rewrite reuse h a y z = h _ _ _

  probe : Private → Same
  probe h y z d = h (single d) y z

  -- Under the swap law, repeated use reveals something exactly when
  -- the first point query already does.
  suffice : Swaps → Independent → Private
  suffice s h = reuse (same s h)

  necessary : Private → Independent
  necessary h y z = probe h y z first

-- Every binary table can be carried in the action. The old Use and
-- constructor computation stay fixed. No test of predicate codes is
-- used other than the existing equivariant two-element twist.
choose : Bit → (n : Nat) → Fin n → Fin n
choose fzero _ x = x
choose (fsuc fzero) n x = twist n x

mark : (Bit → Bit) → ∀ n → Fin n → Bit
mark f 0 x = first
mark f 1 x = first
mark f 2 x = f x
mark f (suc (suc (suc n))) x = first

module Table (f : Bit → Bit) where
  β : Action
  β P y Q = choose (mark f (code P first) y) (Q y)

  cancel : ∀ P y Q d → β P y Q (β P y Q d) ≡ d
  cancel P y Q d with mark f (code P first) y
  ... | fzero = refl
  ... | fsuc fzero = involutive (Q y) d

  recode : ∀ P y Q Q′ (e : Iso (Fin (Q y)) (Fin (Q′ y))) d →
           Iso.to e (β P y Q d) ≡ β P y Q′ (Iso.to e d)
  recode P y Q Q′ e d with mark f (code P first) y
  ... | fzero = refl
  ... | fsuc fzero = equivariant e d

  module T = Test β

  swaps : T.Swaps
  swaps y d with f y
  ... | fzero = refl
  ... | fsuc fzero = refl

  exact : ∀ y → T.read y ≡ f y
  exact y with f y
  ... | fzero = refl
  ... | fsuc fzero = refl

  -- Any other equivariant action with that one-seed table agrees
  -- at both seeds and hence on every finite client above.
  complete : (γ : Action) → Test.Swaps γ → (∀ y → Test.read γ y ≡ f y) →
             ∀ y d → Test.move γ y d ≡ T.move y d
  complete γ h e y fzero = trans (e y) (sym (exact y))
  complete γ h e y (fsuc fzero) = trans (h y first)
    (trans (cong swap (trans (e y) (sym (exact y)))) (sym (swaps y first)))

  agree : (γ : Action) → Test.Swaps γ → (∀ y → Test.read γ y ≡ f y) →
          ∀ t y → Test.run γ t y ≡ T.run t y
  agree γ s e (fixed x) y = refl
  agree γ s e (combine f a b) y rewrite agree γ s e a y | agree γ s e b y = refl
  agree γ s e (ask m a) y rewrite agree γ s e a y = complete γ s e _ _

-- Three behaviours with exactly the same endpoint computation.
module Silent = Table (λ _ → first)
module Flip = Table (λ _ → last)
module Copy = Table (λ y → y)

silent : Silent.T.Identity
silent _ _ = refl

copy : Copy.T.Both
copy = Copy.T.essential fzero≠fsuc

not-silent : ¬ Copy.T.Private
not-silent h = fzero≠fsuc (Copy.T.necessary h first last)

-- A uniform flip changes the point yet gives no payload dependence.
flip-private : Flip.T.Private
flip-private = Flip.T.suffice Flip.swaps (λ _ _ → refl)

flip-fails : ¬ Flip.T.Resets
flip-fails r = fzero≠fsuc (sym (r first first))
