{-# OPTIONS --safe --without-K #-}

-- One equality query with an unknown Unit reply and a fixed neutral.
-- In apply A t star, first is the unknown t, neutral denotes the
-- fixed name z. Both may occur arbitrarily often on either side.
module Wall1.MixedQuery where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (zero; suc; _+_)
open import LawV2.SelfContainmentGenerativity using
  (fzero; _⊎_; inl; inr; ¬_; ⊥; ⊥-elim; cong; trans; sym; _≤_; _<_;
   z≤n; s≤s; ≤-refl; ≤-trans)
open import Wall1.OpenNormalization hiding (stable)
import Wall1.DirectedEvidence as D
import Wall1.ReverseOrder as O

private
  variable
    p q x y a b : Term zero

module Syntax where
  -- Use a single nullary occurrence ask 0 * * as the unknown,
  -- distinct from z. read ignores any formal arguments at that site.
  quote-body : Body zero → Term 1
  quote-body first = ask fzero star star
  quote-body second = star
  quote-body point = star
  quote-body neutral = z
  quote-body (rec A B) = R (quote-body A) (quote-body B)

  read : Term 1 → Term zero → Term zero
  read star t = star
  read z t = z
  read (ask _ _ _) t = t
  read (R a b) t = R (read a t) (read b t)

  -- Substituting any non-point normal form cannot expose new beta
  -- contractions at a variable in a normalized open expression.
  stable : ∀ (a b : Term 1) t → ¬ (t ≡ star) →
           contract (read a t) (read b t) ≡ read (contract a b) t
  stable a star t h = refl
  stable a z t h = refl
  stable a (R b c) t h = refl
  stable a (ask _ _ _) star h = ⊥-elim (h refl)
  stable a (ask _ _ _) z h = refl
  stable a (ask _ _ _) (R _ _) h = refl

  form : Body zero → Term 1
  form A = nf (quote-body A)

  normal : ∀ A t → ¬ (t ≈ star) → nf (apply A t star) ≡ read (form A) (nf t)
  normal first t h = refl
  normal second t h = refl
  normal point t h = refl
  normal neutral t h = refl
  normal (rec A B) t h rewrite normal A t h | normal B t h =
    stable (form A) (form B) (nf t) (λ e → h (complete t star e))

  -- The converse conversion is available even at the point.
  contract-read : ∀ a b t → R (read a t) (read b t) ≈ read (contract a b) t
  contract-read a star t = beta _
  contract-read a z t = same
  contract-read a (R _ _) t = same
  contract-read a (ask _ _ _) t = same

  open-step : ∀ A t → apply A t star ≈ read (form A) t
  open-step first t = same
  open-step second t = same
  open-step point t = same
  open-step neutral t = same
  open-step (rec A B) t = join (under (open-step A t) (open-step B t))
                                (contract-read (form A) (form B) t)

  pair : a ≡ x → b ≡ y → R a b ≡ R x y
  pair refl refl = refl

  left : R a b ≡ R x y → a ≡ x
  left refl = refl

  right : R a b ≡ R x y → b ≡ y
  right refl = refl

  extra : ∀ i j → i ≤ i + j
  extra zero j = z≤n
  extra (suc i) j = s≤s (extra i j)

  -- A subtree with different readings must contain the variable,
  -- so its first reading is at least as large as the first input.
  detect : ∀ A p q → (read A p ≡ read A q) ⊎ (D.size p ≤ D.size (read A p))
  detect star p q = inl refl
  detect z p q = inl refl
  detect (ask _ _ _) p q = inr ≤-refl
  detect (R a b) p q with detect a p q | detect b p q
  ... | inl h | inl k = inl (pair h k)
  ... | inr h | _ = inr (≤-trans h (≤-trans (extra _ (D.size (read b p))) O.inc))
  ... | inl _ | inr k = inr (≤-trans k (≤-trans (O.pad (D.size (read a p)) _) O.inc))

  too-large : p ≡ x → D.size p < D.size x → ⊥
  too-large refl h = O.absurd h

  -- Two different fixed points of a raw tree force it to be the
  -- variable. A proper context cannot contain its own value strictly.
  variable-side : ∀ A p q → ¬ (p ≡ q) → p ≡ read A p → q ≡ read A q →
                  ∀ t → t ≡ read A t
  variable-side star p q diff h k t = ⊥-elim (diff (trans h (sym k)))
  variable-side z p q diff h k t = ⊥-elim (diff (trans h (sym k)))
  variable-side (ask _ _ _) p q diff h k t = refl
  variable-side (R a b) p q diff h k t with detect a p q | detect b p q
  ... | inl i | inl j = ⊥-elim (diff (trans h (trans (pair i j) (sym k))))
  ... | inr i | _ =
    ⊥-elim (too-large h (s≤s (≤-trans i (extra _ (D.size (read b p))))))
  ... | inl _ | inr j =
    ⊥-elim (too-large h (s≤s (≤-trans j (O.pad (D.size (read a p)) _))))

  two-reads : ∀ A B p q → ¬ (p ≡ q) →
              read A p ≡ read B p → read A q ≡ read B q →
              ∀ t → read A t ≡ read B t
  two-reads (ask _ _ _) B p q diff h k = variable-side B p q diff h k
  two-reads A (ask _ _ _) p q diff h k =
    λ t → sym (variable-side A p q diff (sym h) (sym k) t)
  two-reads star star p q diff h k = λ _ → refl
  two-reads z z p q diff h k = λ _ → refl
  two-reads (R a b) (R c d) p q diff h k =
    λ t → pair (two-reads a c p q diff (left h) (left k) t)
               (two-reads b d p q diff (right h) (right k) t)

  reads : ∀ A B p → ¬ (p ≈ star) → apply A p star ≈ apply B p star →
          read (form A) (nf p) ≡ read (form B) (nf p)
  reads A B p live e = trans (sym (normal A p live)) (trans (sound e) (normal B p live))

open Syntax

-- Two inequivalent live solutions imply the identity at *all*
-- inputs. Only the two hypotheses require non-pointness.
rigid : (A B : Body zero) (p q : Term zero) →
        ¬ (p ≈ star) → ¬ (q ≈ star) → ¬ (p ≈ q) →
        apply A p star ≈ apply B p star → apply A q star ≈ apply B q star →
        (t : Term zero) → apply A t star ≈ apply B t star
rigid A B p q hp hq diff e f t =
  join (open-step A t) (join (identical eq) (back (open-step B t)))
  where
  eq = two-reads (form A) (form B) (nf p) (nf q) (λ h → diff (complete p q h))
                 (reads A B p hp e) (reads A B q hq f) t

Universal : Body zero → Body zero → Set
Universal A B = ∀ t → apply A t star ≈ apply B t star

AtMostOneLive : Body zero → Body zero → Set
AtMostOneLive A B =
  ∀ p q → ¬ (p ≈ star) → ¬ (q ≈ star) →
  apply A p star ≈ apply B p star → apply A q star ≈ apply B q star → p ≈ q

module Decision where
  decide : (x y : Term zero) → D.Dec (x ≈ y)
  decide x y with D.decide x y | D.decide y x
  ... | inl p | inl q = inl (D.cycle p q)
  ... | inr n | _ = inr (λ e → n (D.cast e))
  ... | inl _ | inr n = inr (λ e → n (D.cast (back e)))

  unique : ∀ A B → ¬ (Universal A B) → AtMostOneLive A B
  unique A B no p q hp hq e f with decide p q
  ... | inl equal = equal
  ... | inr diff = ⊥-elim (no (rigid A B p q hp hq diff e f))

  separate : ¬ (nf p ≡ nf q) → ¬ (p ≈ q)
  separate h e = h (sound e)

open Decision

-- The same two tests decide universality for every pair of bodies.
-- The other branch does not assert existence of a live solution.
dichotomy : (A B : Body zero) → Universal A B ⊎ AtMostOneLive A B
dichotomy A B with decide (apply A z star) (apply B z star)
                 | decide (apply A (R star z) star) (apply B (R star z) star)
... | inr no | _ = inr (unique A B (λ h → no (h z)))
... | inl _ | inr no = inr (unique A B (λ h → no (h (R star z))))
... | inl e | inl f = inl (rigid A B z (R star z)
     (separate (λ ())) (separate (λ ())) (separate (λ ())) e f)

-- A point and one live solution need not suffice. In
-- R(R(*,t),z) = R(R(*,z),t), setting t to * contracts a different
-- node on each side. Setting t to z makes the two terms identical.
module Sharp where
  A B : Body zero
  A = rec (rec point first) neutral
  B = rec (rec point neutral) first

  at-point : apply A star star ≈ apply B star star
  at-point = complete _ _ refl

  at-z : apply A z star ≈ apply B z star
  at-z = same

  fails : ¬ (apply A (R star z) star ≈ apply B (R star z) star)
  fails = separate (λ ())
