{-# OPTIONS --safe --without-K #-}

-- A fixed finite menu can pin every possible normalized reply of
-- the direct programs iff it actually exposes the variable. In fact
-- it suffices to test a single reply chosen from a field-size bound.
module Wall1.UniversalTests where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Agda.Builtin.Unit using (tt)
open import LawV2.SelfContainmentGenerativity using
  (Fin; fzero; fsuc; ¬_; ⊥; ⊥-elim; inl; inr; _≤_; z≤n; s≤s; ≤-refl; ≤-trans; subst; cong; sym)
open import Wall1.UnitFactors using (Form; pt; up; Live; eye; pad; fork; id-r; combine)
open import Wall1.PositiveFields using (module Menu; leaves; mass)
open import Wall1.SingleField using (generate)
open import Wall1.ReplyGrammar using (Ready; begin; hit; more)
import Wall1.ReverseOrder as O

private
  variable
    n : Nat
    I : Set

Visible : (I → Form) → Set
Visible {I} C = Σ I λ i → C i ≡ up eye

Complete : (I → Form) → Set
Complete C = ∀ H → Ready (up H) → Menu.Strict C H

-- If the bare variable is available one can even construct a reply
-- of any live shape. There is no finiteness premise in this direction.
direct : (C : I → Form) → Visible C → ∀ H → Menu.Direct C H
direct C (i , e) H = generate C H i eye e (H , id-r H)

sufficient : (C : I → Form) → Visible C → Complete C
sufficient C v H _ = Menu.sufficient C H (inl (direct C v H))

private
  extra : ∀ i j → i ≤ i + j
  extra zero j = z≤n
  extra (suc i) j = s≤s (extra i j)

  plus-one : ∀ k → k + 1 ≡ suc k
  plus-one zero = refl
  plus-one (suc k) = cong suc (plus-one k)

  data Last : Live → Set where
    first : Last (pad eye)
    next : ∀ a → Last (fork a eye)

-- Start at R(*,z) and append k calls at z. The last right argument
-- must be available separately. At k = 0 no field can be live.
target : Nat → Live
target zero = pad eye
target (suc k) = fork (target k) eye

ready : ∀ k → Ready (up (target k))
ready zero = hit begin
ready (suc k) = more eye (ready k)

size : ∀ k → leaves (target k) ≡ suc k
size zero = refl
size (suc k) rewrite size k = plus-one (suc k)

private
  last : ∀ k → Last (target k)
  last zero = first
  last (suc k) = next _

  nontrivial : ∀ k → ¬ (target k ≡ eye)
  nontrivial zero ()
  nontrivial (suc k) ()

module _ (C : I → Form) (k : Nat) (small : ∀ i → mass (C i) ≤ k) where
  open Menu C (target k) hiding (necessary; sufficient)

  private
    large : suc k ≤ leaves (target k)
    large = subst (suc k ≤_) (sym (size k)) ≤-refl

    -- Answer-dependent constructions of a field would exceed its
    -- leaf budget. This rules out every indirect check at this target.
    impossible : ∀ x → mass x ≤ k → Encoded x → ⊥
    impossible pt _ ()
    impossible (up t) h (p , u) =
      O.absurd (≤-trans large
        (≤-trans (O.pad (mass (drop p)) (leaves (target k))) (≤-trans (charge p u) h)))

    bare : ∀ {a} → Build a → a ≡ eye → Visible C
    bare supply e = ⊥-elim (nontrivial k e)
    bare (copy i e) refl = i , e
    bare (wrap _) ()
    bare (fork′ _ _) ()

    extract : ∀ {a} (p : Build a) →
              Last a → suc k ≤ leaves a → ¬ Uses p → Visible C
    extract supply _ _ no = ⊥-elim (no tt)
    extract (copy i e) _ h _ =
      ⊥-elim (O.absurd (≤-trans h (subst (λ x → mass x ≤ k) e (small i))))
    extract (wrap p) first _ _ = bare p refl
    extract (fork′ _ b) (next _) _ _ = bare b refl

  bounded : Strict → Visible C
  bounded s with Menu.necessary C (target k) s
  ... | inl (p , no) = extract p (last k) large no
  ... | inr (i , u) = ⊥-elim (impossible (C i) (small i) u)

-- For a finite menu use the sum of the field masses as a simple bound.
budget : (Fin n → Form) → Nat
budget {zero} C = zero
budget {suc n} C = mass (C fzero) + budget (λ i → C (fsuc i))

private
  small-menu : (C : Fin n → Form) → ∀ i → mass (C i) ≤ budget C
  small-menu {suc n} C fzero = extra _ _
  small-menu {suc n} C (fsuc i) =
    ≤-trans (small-menu (λ j → C (fsuc j)) i) (O.pad _ _)

one : (C : Fin n → Form) → Menu.Strict C (target (budget C)) → Visible C
one C = bounded C (budget C) (small-menu C)

necessary : (C : Fin n → Form) → Complete C → Visible C
necessary C all = one C (all (target (budget C)) (ready (budget C)))

-- Sharpness. Every test suite consisting of ready targets of at most
-- k leaves each can be passed by storing the targets themselves. For
-- a finite suite this counterexample is a finite menu of the same
-- length. Its field masses are exactly the target leaf counts. This
-- statement allows arbitrary menu length, with no fixed total budget.
module Store (H : I → Live) (legal : ∀ i → Ready (up (H i))) where
  fields : I → Form
  fields i = up (H i)

  passes : ∀ i → Menu.Strict fields (H i)
  passes i = Menu.sufficient fields (H i)
    (inl (Menu.copy i refl , (λ ())))

  within : ∀ k → (∀ i → leaves (H i) ≤ k) → ∀ i → mass (fields i) ≤ k
  within k h = h

  private
    not-eye : ∀ a b → ¬ (combine a (up b) ≡ up eye)
    not-eye pt b ()
    not-eye (up a) b ()

    excludes : ∀ {x} → Ready x → ¬ (x ≡ up eye)
    excludes (hit {a} _) = not-eye a eye
    excludes (more {a} b _) = not-eye a b

  hidden : ¬ Visible fields
  hidden (i , e) = excludes (legal i) e
