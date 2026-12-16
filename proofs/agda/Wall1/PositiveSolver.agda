{-# OPTIONS --safe --without-K #-}

-- Solve A(r,w) = B(r,w) in the unary Unit syntax. Neither a proposed
-- r nor evidence that any solution exists is an input to the search.
module Wall1.PositiveSolver where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import LawV2.SelfContainmentGenerativity using
  (¬_; ⊥-elim; _⊎_; inl; inr; trans; sym; subst; _≤_; _<_; s≤s; ≤-refl; ≤-trans)
open import Wall1.OpenNormalization
open import Wall1.DirectedEvidence using (Dec; size)
open import Wall1.MixedQuery using (Universal)
open Wall1.MixedQuery.Syntax using (read; form; reads; open-step; left; right; pair; extra; too-large)
open Wall1.MixedQuery.Decision using (decide)
import Wall1.ReverseOrder as O

private
  variable
    a b c d : Term 1
    x y : Term 0

-- Literal inclusion preserves every node. In particular, no selector
-- representing the unknown r can occur inside a lifted tree.
lift : Term 0 → Term 1
lift star = star
lift z = z
lift (R a b) = R (lift a) (lift b)

infix 4 _⊲_
data _⊲_ (p : Term 1) : Term 1 → Set where
  here : p ⊲ p
  base : p ⊲ a → p ⊲ R a b
  arg : p ⊲ b → p ⊲ R a b

Located : Term 1 → Term 1 → Term 0 → Set
Located a b p = (lift p ⊲ a) ⊎ (lift p ⊲ b)

Yes : Body 0 → Body 0 → Term 0 → Set
Yes A B p = apply A p star ≈ apply B p star

private
  -- Opposite an occurrence of r, a subtree is either pure, just r,
  -- or strictly bigger than its argument. The last case is the occurs
  -- check. These are structural readings before any additional beta.
  data Shape (a : Term 1) : Set where
    pure : ∀ p → lift p ≡ a → (∀ t → read a t ≡ p) → Shape a
    hole : (∀ t → read a t ≡ t) → Shape a
    larger : (∀ t → size t < size (read a t)) → Shape a

  pair′ : a ≡ c → b ≡ d → R a b ≡ R c d
  pair′ refl refl = refl

  weak : x ≡ y → size y ≤ size x
  weak refl = ≤-refl

  shape : ∀ a → Shape a
  shape star = pure star refl (λ _ → refl)
  shape z = pure z refl (λ _ → refl)
  shape (ask _ _ _) = hole (λ _ → refl)
  shape (R a b) with shape a | shape b
  ... | pure p l h | pure q r k =
    pure (R p q) (pair′ l r) (λ t → pair (h t) (k t))
  ... | hole h | _ = larger (λ t →
    s≤s (≤-trans (weak (h t)) (extra _ (size (read b t)))))
  ... | larger h | _ = larger (λ t →
    s≤s (≤-trans (≤-trans O.inc (h t)) (extra _ (size (read b t)))))
  ... | pure _ _ _ | hole h = larger (λ t →
    s≤s (≤-trans (weak (h t)) (O.pad (size (read a t)) _)))
  ... | pure _ _ _ | larger h = larger (λ t →
    s≤s (≤-trans (≤-trans O.inc (h t)) (O.pad (size (read a t)) _)))

  -- Stop at the first discrepancy. A forced candidate is necessary,
  -- but the rest of the equation may still rule it out.
  data Scan (a b : Term 1) : Set where
    agree : (∀ t → read a t ≡ read b t) → Scan a b
    clash : (∀ t → ¬ (read a t ≡ read b t)) → Scan a b
    force : ∀ p → Located a b p → (∀ t → read a t ≡ read b t → t ≡ p) → Scan a b

  against : ∀ i a b c → Scan (ask i a b) c
  against i a b c with shape c
  ... | pure p e h = force p (inr (subst (lift p ⊲_) e here)) (λ t k → trans k (h t))
  ... | hole h = agree (λ t → sym (h t))
  ... | larger h = clash (λ t k → too-large k (h t))

  reverse : Scan a b → Scan b a
  reverse (agree h) = agree (λ t → sym (h t))
  reverse (clash h) = clash (λ t k → h t (sym k))
  reverse (force p (inl l) h) = force p (inr l) (λ t k → h t (sym k))
  reverse (force p (inr r) h) = force p (inl r) (λ t k → h t (sym k))

  scan : ∀ a b → Scan a b
  scan (ask i x y) b = against i x y b
  scan a (ask i x y) = reverse (against i x y a)
  scan star star = agree (λ _ → refl)
  scan z z = agree (λ _ → refl)
  scan star z = clash (λ _ ())
  scan z star = clash (λ _ ())
  scan star (R _ _) = clash (λ _ ())
  scan z (R _ _) = clash (λ _ ())
  scan (R _ _) star = clash (λ _ ())
  scan (R _ _) z = clash (λ _ ())
  scan (R a b) (R c d) with scan a c
  ... | clash h = clash (λ t e → h t (left e))
  ... | force p (inl l) h = force p (inl (base l)) (λ t e → h t (left e))
  ... | force p (inr r) h = force p (inr (base r)) (λ t e → h t (left e))
  ... | agree h with scan b d
  ...   | agree k = agree (λ t → pair (h t) (k t))
  ...   | clash k = clash (λ t e → k t (right e))
  ...   | force p (inl l) k = force p (inl (arg l)) (λ t e → k t (right e))
  ...   | force p (inr r) k = force p (inr (arg r)) (λ t e → k t (right e))

  change : ∀ A B → x ≈ y → Yes A B x → Yes A B y
  change A B e h = join (back (respects A e same)) (join h (respects B e same))

-- The literal subtree lies in a normalized side before instantiating r.
-- The candidate itself is normal, and characterizes every live solution.
record Answer (A B : Body 0) : Set where
  constructor found
  field
    value : Term 0
    live : ¬ (value ≈ star)
    normal : nf value ≡ value
    subtree : Located (form A) (form B) value
    accepts : Yes A B value
    unique : ∀ t → ¬ (t ≈ star) → Yes A B t → nf t ≡ value

data Result (A B : Body 0) : Set where
  universal : Universal A B → Result A B
  absent : (∀ t → ¬ (t ≈ star) → ¬ (Yes A B t)) → Result A B
  single : Answer A B → Result A B

private
  check : ∀ A B p → Located (form A) (form B) p →
          (∀ t → ¬ (t ≈ star) → Yes A B t → nf t ≡ p) → Result A B
  check A B p tree unique with decide p star | decide (apply A p star) (apply B p star)
  ... | inl e | _ = absent (λ t live h → live
    (join (reduces t) (join (identical (unique t live h)) e)))
  ... | _ | inr no = absent (λ t live h → no
    (change A B (join (reduces t) (identical (unique t live h))) h))
  ... | inr live | inl h = single (found p live (unique p live h) tree h unique)

classify : ∀ A B → Result A B
classify A B with scan (form A) (form B)
... | agree h = universal (λ t → join (open-step A t)
  (join (identical (h t)) (back (open-step B t))))
... | clash no = absent (λ t live h → no (nf t) (reads A B t live h))
... | force p tree k = check A B p tree (λ t live h → k (nf t) (reads A B t live h))

-- Replacing r by the point may expose a redex. Handle that case outside
-- the structural scan. A query that rejects it has at most one answer.
strict : ∀ A B → ¬ (Yes A B star) → Answer A B ⊎ (∀ t → ¬ (Yes A B t))
strict A B no with classify A B
... | universal h = ⊥-elim (no (h star))
... | single answer = inl answer
... | absent reject = inr (λ t h → reject t (λ e → no (change A B e h)) h)

solve : ∀ A B → Dec (Σ (Term 0) (Yes A B))
solve A B with decide (apply A star star) (apply B star star)
... | inl h = inl (star , h)
... | inr no with strict A B no
...   | inl answer = inl (Answer.value answer , Answer.accepts answer)
...   | inr reject = inr (λ { (t , h) → reject t h })

recover : ∀ A B t → ¬ (Yes A B star) → Yes A B t → Located (form A) (form B) (nf t)
recover A B t no h with strict A B no
... | inr reject = ⊥-elim (reject t h)
... | inl answer = subst (Located (form A) (form B))
  (sym (Answer.unique answer t (λ e → no (change A B e h)) h)) (Answer.subtree answer)

-- Reduction checks exercise the solver with no prior value supplied.
module Checks where
  private
    data Output : Set where
      none : Output
      some : Term 0 → Output

    run : Body 0 → Body 0 → Output
    run A B with solve A B
    ... | inl (p , _) = some p
    ... | inr _ = none

    L : Body 0 → Body 0
    L = rec point

    wrapped : run (L first) (L (L neutral)) ≡ some (R star z)
    wrapped = refl

    incompatible : run (L first) (rec neutral neutral) ≡ none
    incompatible = refl

    cycle : run first (rec first neutral) ≡ none
    cycle = refl

    later-conflict : run (rec first first) (rec neutral (L neutral)) ≡ none
    later-conflict = refl

    point-only : run first (L first) ≡ some star
    point-only = refl
