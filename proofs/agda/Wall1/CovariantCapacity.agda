{-# OPTIONS --safe --without-K #-}

module Wall1.CovariantCapacity where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Agda.Builtin.Nat using (Nat)
open import LawV2.SelfContainmentGenerativity
  using (⊥; ⊤; tt; ¬_; _×_; _,_; cong; sym; trans; Iso; Injective;
         Fin; fzero; fsuc; fin-inj-le; _≤_; s≤s)
open import Wall1.RetainSeal using (module Archived; module Use)
open Archived using (State; forward; start; old; q; p; Handle)
open import Wall1.RetainFour using
  (Command; Test; t0011; t1100; t0101; t1010; t1001; t0110;
   read; Word; stop; prior; add; run; after; module Rule; at-archive)
import Wall1.CovariantAudit as Audit
open Iso

-- Public observation versus representing the whole service.
-- Unary programs may be arbitrarily long. Removing the new generator
-- makes the specific public comparison impossible in this grammar.
Old : Word → Set
Old stop = ⊤
Old (prior w) = Old w
Old (add w) = ⊥

unchanged : ∀ g w → Old w → ∀ z → run g w z ≡ old z
unchanged g stop _ z = refl
unchanged g (prior w) ok z = unchanged g w ok (forward q z)
unchanged g (add w) () z

module Chosen (g : Command) (win : Rule.Eligible g) where
  distinguish : Word → Set
  distinguish w = ¬ (run g w (forward p start) ≡ run g w (forward q start))

  exercised : distinguish (add stop)
  exercised = at-archive g win

  deletion : ∀ w → Old w → ¬ distinguish w
  deletion w ok d = d (trans (unchanged g w ok start)
                       (sym (unchanged g w ok (forward q start))))

  -- No new rule to reindex a context is used in this replay.
  module Recorded = Use Archived.parity Archived.execute forward Archived.ok
                     (λ (_ : ⊤) z → old (to g z)) start

  -- A second question, genuinely stronger. The receiver must get one
  -- code before the later State is supplied. Every executable balanced
  -- table must be handled, using ONE evaluator even across tests.
  record Codes (C : Set) : Set where
    field
      eval : C → State → Bool
      prepare : ∀ t → after g t → C
      correct : ∀ t u z → eval (prepare t u) z ≡ read t z

  -- The metatheoretic six-element carrier always suffices if admitted
  -- with its evaluator. This is not an automatic object declaration.
  six : Codes Test
  six = record { eval = read ; prepare = λ t _ → t ; correct = λ _ _ _ → refl }

  -- The closed-table decision procedure now extracts actual programs
  -- for all six rows, even from a purely negative ranking certificate.
  Full = ∀ t → after g t
  programs : Full
  programs = Audit.Check.full g win

  row : Fin 6 → Test
  row fzero = t0011
  row (fsuc fzero) = t1100
  row (fsuc (fsuc fzero)) = t0101
  row (fsuc (fsuc (fsuc fzero))) = t1010
  row (fsuc (fsuc (fsuc (fsuc fzero)))) = t1001
  row (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = t0110

  -- The first three responses already identify the balanced row.
  index : Bool → Bool → Bool → Fin 6
  index false false _ = fzero
  index true true _ = fsuc fzero
  index false true false = fsuc (fsuc fzero)
  index true false true = fsuc (fsuc (fsuc fzero))
  index true false false = fsuc (fsuc (fsuc (fsuc fzero)))
  index false true true = fsuc (fsuc (fsuc (fsuc (fsuc fzero))))

  identify : (State → Bool) → Fin 6
  identify f = index (f (false , false)) (f (false , true)) (f (true , false))

  round : ∀ i → identify (read (row i)) ≡ i
  round fzero = refl
  round (fsuc fzero) = refl
  round (fsuc (fsuc fzero)) = refl
  round (fsuc (fsuc (fsuc fzero))) = refl
  round (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
  round (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl

  name : ∀ t → row (identify (read t)) ≡ t
  name t0011 = refl
  name t1100 = refl
  name t0101 = refl
  name t1010 = refl
  name t1001 = refl
  name t0110 = refl

  -- Six distinct slots in ANY licensed carrier suffice if the
  -- retraction and joint lookup can also be executed.
  tabulate : {C : Set} → (encode : Fin 6 → C) → (decode : C → Fin 6) →
             (∀ i → decode (encode i) ≡ i) → Codes C
  tabulate encode decode back = record
    { eval = λ c z → read (row (decode c)) z
    ; prepare = λ t _ → encode (identify (read t))
    ; correct = λ t _ z → cong (λ s → read s z)
        (trans (cong row (back (identify (read t)))) (name t)) }

  module Bound {C : Set} (codes : Codes C) where
    open Codes codes
    get : C → Fin 6
    get u = identify (eval u)

    module All (full : Full) where
      send : Fin 6 → C
      send i = prepare (row i) (full (row i))

      retract : ∀ i → get (send i) ≡ i
      retract i rewrite correct (row i) (full (row i)) (false , false)
                      | correct (row i) (full (row i)) (false , true)
                      | correct (row i) (full (row i)) (true , false) = round i

      injective : Injective send
      injective {i} {j} eq = trans (sym (retract i)) (trans (cong get eq) (retract j))

    too-small : {n : Nat} → ¬ (6 ≤ n) → (pack : C → Fin n) → ¬ Injective pack
    too-small no pack mono = no
      (fin-inj-le (λ i → pack (All.send programs i))
          (λ eq → All.injective programs (mono eq)))

  no-four : ¬ Codes (Fin 4)
  no-four codes = Bound.too-small codes
    (λ { (s≤s (s≤s (s≤s (s≤s ())))) }) (λ i → i) (λ p → p)

  -- Any two-variable expression built from projections, constants
  -- and unary nodes depends on at most one input. Even if one can
  -- serialize every table, this grammar cannot run a varying code.
  data Unary (C : Set) : (C → State → Bool) → Set where
    left : (f : C → Bool) → Unary C (λ c _ → f c)
    right : (f : State → Bool) → Unary C (λ _ z → f z)

  no-unary : ∀ {C} (d : Codes C) → ¬ Unary C (Codes.eval d)
  no-unary d ev = bad (Codes.eval d) ev programs (Codes.prepare d) (Codes.correct d)
    where
    bad : ∀ {C} (eval : C → State → Bool) → Unary C eval → Full →
          (prepare : ∀ t → after g t → C) →
          (∀ t u z → eval (prepare t u) z ≡ read t z) → ⊥
    bad _ (left f) full prep ok with
      trans (sym (ok t0011 (full t0011) (false , false))) (ok t0011 (full t0011) start)
    ... | ()
    bad _ (right f) full prep ok with
      trans (sym (ok t1100 (full t1100) start)) (ok t0011 (full t0011) start)
    ... | ()
