{-# OPTIONS --safe --without-K #-}
module StreamA.CommonTickets where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)

data Void : Set where
data _≤_ : Nat → Nat → Set where
  base : ∀ {a} → 0 ≤ a
  lift : ∀ {a b} → a ≤ b → suc a ≤ suc b

inc : ∀ {a b} → a ≤ b → a ≤ suc b
inc base = base
inc (lift h) = lift (inc h)

sym : ∀ {x y : Bool} → x ≡ y → y ≡ x
sym refl = refl

trans : ∀ {x y z : Bool} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

-- Each row contains an output pair at each setting 00,01,10,11.
-- Its columns can have different original orderings before alignment.
record Row : Set where
  constructor row
  field
    a b c d e f g h : Bool
open Row

record Local (r : Row) : Set where
  field
    x0 : a r ≡ c r
    x1 : e r ≡ g r
    y0 : b r ≡ f r
    y1 : d r ≡ h r

-- A loss occurs for unequal outputs at 00,01,10 or equal outputs at 11.
-- Indicator of at least one loss. More than one still pays for only one row.
same : Bool → Bool → Bool
same true x = x
same false false = true
same false true = false

yes : ∀ u v → same u v ≡ true → u ≡ v
yes true true _ = refl
yes false false _ = refl

no : ∀ u v → same u v ≡ false → u ≡ v → Void
no false .false () refl
no true .true () refl

cost : Bool → Bool → Bool → Bool → Nat
cost true true true false = 0
cost _ _ _ _ = 1

charge : Row → Nat
charge r = cost (same (a r) (b r)) (same (c r) (d r))
                (same (e r) (f r)) (same (g r) (h r))

impossible : 1 ≡ 0 → Void
impossible ()

cannot-win : ∀ r → Local r → charge r ≡ 0 → Void
cannot-win r l bad with same (a r) (b r) in ab | same (c r) (d r) in cd
                      | same (e r) (f r) in ef | same (g r) (h r) in gh
... | true | true | true | false = no (g r) (h r) gh
  (trans (sym (Local.x1 l)) (trans (yes (e r) (f r) ef) (trans (sym (Local.y0 l))
    (trans (sym (yes (a r) (b r) ab)) (trans (Local.x0 l) (trans (yes (c r) (d r) cd) (Local.y1 l)))))))
... | true | true | true | true = impossible bad
... | true | true | false | _ = impossible bad
... | true | false | _ | _ = impossible bad
... | false | _ | _ | _ = impossible bad

data Ticket : Set where
  shared : ∀ r → Local r → Ticket
  other : Row → Ticket

entry : Ticket → Row
entry (shared r _) = r
entry (other r) = r

common losses : List Ticket → Nat
common [] = 0
common (shared _ _ ∷ xs) = suc (common xs)
common (other _ ∷ xs) = common xs
losses [] = 0
losses (t ∷ xs) = charge (entry t) + losses xs

pad : ∀ k {a b} → a ≤ b → a ≤ (k + b)
pad zero h = h
pad (suc k) h = inc (pad k h)

ceiling : ∀ xs → common xs ≤ losses xs
ceiling [] = base
ceiling (other r ∷ xs) = pad (charge r) (ceiling xs)
ceiling (shared r l ∷ xs) with charge r in eq
... | zero with cannot-win r l eq
...   | ()
ceiling (shared r l ∷ xs) | suc k = lift (pad k (ceiling xs))
