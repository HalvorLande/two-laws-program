{-# OPTIONS --safe --without-K #-}

-- Locate a mandatory elimination in a direct transfer. The witness
-- tells which branch of each composition contains the call. This is
-- stronger than refuting the simultaneous absence of all such calls.
module Wall1.FixedCall where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat)
open import LawV2.SelfContainmentGenerativity using
  (Fin; ⊥; _×_; _,_; _⊎_; inl; inr)
open import Wall1.OpenNormalization
open import Wall1.DirectedEvidence
import Wall1.FixedIndices as F

-- Other selectors in intermediate terms are unrestricted. Even S = T
-- is allowed. The indices x and y still differ because u is not *.
module Calls {n : Nat} (S T : Fin n) where
  private
    variable
      a b c t : Term n
      i j : Fin n

    u x y : Term n
    u = ask S star star
    x = ask T star star
    y = ask T u u

  Used : a ↝ b → Set
  Used (cast _) = ⊥
  Used (use _ t) = t ≈ u
  Used (then-do h k) = Used h ⊎ Used k

  private
    before : a ↝ b → b ≈ star → a ≈ star
    before h e = cycle (then-do h (cast e)) (forward _)

    -- A recursor can expose a selector only by contracting.
    peel : R a b ≈ ask i c t → (a ≈ ask i c t) × (b ≈ star)
    peel {a} {b} {i} {c} {t} e with invert (nf a) (nf b) (sound e)
      where
      invert : ∀ l r → contract l r ≡ nf (ask i c t) →
               (l ≡ nf (ask i c t)) × (r ≡ star)
      invert l star eq = eq , refl
      invert l z ()
      invert l (R _ _) ()
      invert l (ask _ _ _) ()
    ... | h , k = complete _ _ h , complete _ _ k

    args : ask i a b ≈ ask j c t → (i ≡ j) × (a ≈ c) × (b ≈ t)
    args {i} {a} {b} {j} {c} {t} e with invert (sound e)
      where
      invert : ∀ {i j} {p q r s : Term n} →
               ask i p q ≡ ask j r s → (i ≡ j) × (p ≡ r) × (q ≡ s)
      invert refl = refl , (refl , refl)
    ... | tag , (h , k) = tag , (complete a c h , complete b t k)

    -- At the final seed u either the substituted argument was u
    -- itself or the body already produced u at the point.
    atom : ∀ (A : Body n) → at A t ≈ u → (t ≈ u) ⊎ (at A star ≈ u)
    atom first e = inl e
    atom second e = inr e
    atom point e = inr e
    atom neutral e = inr e
    atom {t} (rec A B) e with peel e
    ... | l , r with atom A l
    ...   | inl p = inl p
    ...   | inr p = inr (join (under p (before (use B t) r)) (beta u))
    atom {t} (call i A B) e with args e
    ... | refl , (l , r) = inr (inside S (before (use A t) l) (before (use B t) r))

    Prior : Term n → Set
    Prior a = (a ≈ y) ⊎ (a ≈ star)

    one : ∀ (A : Body n) → at A t ≈ y → (t ≈ u) ⊎ Prior (at A star)
    one first e = inr (inr same)
    one second e = inr (inr same)
    one point e = inr (inr same)
    one neutral e = inr (inl e)
    one {t} (rec A B) e with peel e
    ... | l , r with one A l
    ...   | inl p = inl p
    ...   | inr (inl p) = inr (inl (join (under p (before (use B t) r)) (beta y)))
    ...   | inr (inr p) = inr (inr (join (under p (before (use B t) r)) (beta star)))
    one (call i A B) e with args e
    ... | refl , (l , r) with atom A l | atom B r
    ...   | inl p | _ = inl p
    ...   | inr _ | inl p = inl p
    ...   | inr p | inr q = inr (inl (inside T p q))

  locate : (h : a ↝ b) → b ≈ y → Used h ⊎ Prior a
  locate (cast e) g = inr (inl (join e g))
  locate (use A t) e = one A e
  locate (then-do h k) e with locate k e
  ... | inl p = inl (inr p)
  ... | inr (inr p) = inr (inr (before h p))
  ... | inr (inl p) with locate h p
  ...   | inl q = inl (inl q)
  ...   | inr q = inr q

  required : (h : x ↝ y) → Used h
  required h with locate h same
  ... | inl p = p
  ... | inr (inl e) with sound e
  ...   | ()
  required h | inr (inr e) with sound e
  ...   | ()

Used : ∀ {a b : Term 2} → a ↝ b → Set
Used = Calls.Used F.S F.T

required : (h : F.x ↝ F.y) → Used h
required = Calls.required F.S F.T
