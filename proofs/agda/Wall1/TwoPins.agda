{-# OPTIONS --safe --without-K #-}

module Wall1.TwoPins where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.SelfContainmentGenerativity
  using (⊥; ¬_; ⊤; tt; _×_; _,_; _⊎_; inl; inr; cong; trans; sym; subst;
         iso; Iso; iso-to-inj; ⊥-elim)
open import Wall1.IndependentFork
open import Wall1.Reconciliation using (identity; module Pair)
open import Wall1.ComparisonData using (Data)
open Iso

open Pair Bool Bool

flip : Bool → Bool
flip false = true
flip true = false

moved : (b : Bool) → ¬ (flip b ≡ b)
moved false ()
moved true ()

swap : Link
swap = iso flip flip twice twice
  where
  twice : ∀ b → flip (flip b) ≡ b
  twice false = refl
  twice true = refl

reach : (u v : Bool) → Σ Link (λ b → to b u ≡ v)
reach false false = identity , refl
reach false true = swap , refl
reach true false = swap , refl
reach true true = identity , refl

equal : Bool → Bool → Bool
equal false y = flip y
equal true y = y

yes : ∀ u → equal u u ≡ true
yes false = refl
yes true = refl

no : ∀ u → equal u (flip u) ≡ false
no false = refl
no true = refl

separates : ∀ u {v w} → equal u v ≡ equal u w → v ≡ w
separates false = iso-to-inj swap
separates true p = p

agree : ∀ a b → a ≡ b → equal a b ≡ true
agree a _ refl = yes a

disagree : ∀ a b → ¬ (a ≡ b) → equal a b ≡ false
disagree false false n = ⊥-elim (n refl)
disagree false true n = refl
disagree true false n = refl
disagree true true n = ⊥-elim (n refl)

same-answer : (h : Link) (a b : Bool) → equal (to h a) (to h b) ≡ equal a b
same-answer h false false = yes (to h false)
same-answer h true true = yes (to h true)
same-answer h false true = disagree _ _ (λ p → moved true (iso-to-inj h p))
same-answer h true false = disagree _ _ (λ p → moved false (iso-to-inj h p))

-- This is the entire local computation. Deliver the source pin and
-- compare with the resident pin. No new act of commitment is involved.
answer : Bool → Bool → Link → Bool
answer x y f = equal (to f x) y

invariant : ∀ {x y f u v g} → Change x y f u v g → answer x y f ≡ answer u v g
invariant {x} {y} {f} {u} {v} {g} c =
  trans (sym (same-answer right (to f x) y))
    (trans (cong (λ z → equal z (to right y)) (trans (square x) (cong (to g) source)))
           (cong (equal (to g u)) target))
  where open Change c

-- At fixed source the answer is a complete invariant, even if the
-- private receiver mark has changed spelling.
post-pin : ∀ x y v f g → answer x y f ≡ answer x v g → to (post f g) y ≡ v
post-pin x y v f g p =
  separates (to g x)
    (trans (sym (cong (λ z → equal z (to (post f g) y)) (post-square f g x)))
      (trans (same-answer (post f g) (to f x) y) p))

complete : ∀ {x y f g} → answer x y f ≡ answer x y g → Same x y f g
complete {x} {y} {f} {g} p =
  change identity (post f g) refl (post-pin x y y f g p) (post-square f g)

-- A two-slot bijection is determined by the image of a single position.
-- Thus at FIXED endpoints one bit recovers the entire forward operation.
determined : ∀ x y f g → answer x y f ≡ answer x y g → Pointwise f g
determined x y f g eq u = fixed (post f g) y (post-pin x y y f g eq) (to f u) (to g u)
                                 (post-square f g u)
  where
  fixed : ∀ h v → to h v ≡ v → ∀ z w → to h z ≡ w → z ≡ w
  fixed h v e z w p = separates v (trans (sym (same-answer h v z))
    (trans (cong (λ a → equal a (to h z)) e) (cong (equal v) p)))

-- Every such recoding is also a genuine symmetry of the histories.
rename-world : ∀ {x y f u v g} (c : Change x y f u v g) →
  let e = λ { L → Change.left c ; R → Change.right c }
  in Rename.image e (prepared x y) ≡ prepared u v
rename-world {x} {y} {f} {u} {v} {g} c =
  trans (cong (λ z → prepared z (to right y)) source) (cong (prepared u) target)
  where open Change c

-- Exact policy classification. The source is fixed throughout, so
-- this result even allows admission to read all of the left context.
module Table (x : Bool) (allow : Bool → Link → Set) (cov : Policy.Covariant allow) where
  pin-at : Bool → Bool
  pin-at true = x
  pin-at false = flip x

  row : Bool → Set
  row b = allow (pin-at b) identity

  index : (b : Bool) → answer x (pin-at b) identity ≡ b
  index true = yes x
  index false = no x

  exchange : ∀ y v f g → answer x y f ≡ answer x v g → allow y f → allow v g
  exchange y v f g p ok = subst (λ w → allow w g) (post-pin x y v f g p)
    (cov (post f g) y f g (post-square f g) ok)

  classify : ∀ y f → allow y f → row (answer x y f)
  classify y f = exchange y (pin-at b) f identity (sym (index b))
    where b = answer x y f

  realize : ∀ y f → row (answer x y f) → allow y f
  realize y f = exchange (pin-at b) y identity f (index b)
    where b = answer x y f

  -- Selecting only one nonempty row gives a detector of the receiver
  -- pin at a fixed proposal. Even the refusal is then informative.
  single : ∀ b → row b → ¬ row (flip b) → ∀ y f →
           (allow y f → answer x y f ≡ b) × (answer x y f ≡ b → allow y f)
  single b ok bad y f =
    (λ a → unique b (answer x y f) bad (classify y f a)) ,
    (λ p → realize y f (subst row (sym p) ok))
    where
    unique : ∀ u v → ¬ row (flip u) → row v → v ≡ u
    unique false false n h = refl
    unique false true n h = ⊥-elim (n h)
    unique true false n h = ⊥-elim (n h)
    unique true true n h = refl

-- Conversely, any two-row table produces a covariant policy.
by-answer : Bool → (Bool → Set) → Bool → Link → Set
by-answer x t y f = t (answer x y f)

covariant : (x : Bool) (t : Bool → Set) → Policy.Covariant (by-answer x t)
covariant x t b y f g sq = subst t (invariant {x} {y} {f} {x} {to b y} {g}
  (change identity b refl refl sq))

-- The general split applies to every allowed policy satisfying the
-- assumptions. Neither the two permitted maps nor their labels are input.
module At (x y : Bool) where
  c = local L x
  d = local R y
  -- The private commitment at the target is exactly the probe used in
  -- the test. An admitted map transports the source value to that probe.
  probe : (f : Link) → answer x y f ≡ equal (to f (pin c)) (pin d)
  probe _ = refl

  module Investigation (allow : Bool → Link → Set) where
    module P = Policy allow
    module A = P.At (pin c) (pin d)

    theorem : P.Covariant → P.Blind → P.Available → A.Split
    theorem cov blind a = A.force cov blind a reach (flip y) (moved y)

    module Result (w : A.Split) where
      open A.Split w
      code : A.Op → Bool
      code m = answer x y (fst m)

      both : (code meet ≡ true) × (code apart ≡ false)
      both = agree _ _ hits , disagree _ _ misses

      sound : ∀ m n → Same x y (fst m) (fst n) → code m ≡ code n
      sound m n = invariant

      exact : ∀ m n → code m ≡ code n → Same x y (fst m) (fst n)
      exact m n = complete

      choose : Bool → A.Op
      choose true = meet
      choose false = apart

      decodes : ∀ b → code (choose b) ≡ b
      decodes true = _×_.proj₁ both
      decodes false = _×_.proj₂ both

      executes : (m : A.Op) → Pointwise (fst (choose (code m))) (fst m)
      executes m = determined x y (fst (choose (code m))) (fst m) (decodes (code m))

      transport-data : Data (Position c) (Position d) A.Op (pin c) (pin d)
      transport-data = diagram

  -- One reachable world, two passive comparisons of precisely the
  -- same positions. Choosing the other commitment order changes nothing.
  Accept : Bool → Link → Set
  Accept _ _ = ⊤

  module All = Investigation Accept

  witness : All.A.Split
  witness = All.theorem (λ _ _ _ _ _ _ → tt) (λ _ _ _ _ → tt) (y , identity , tt)

  verified : (¬ (left-first x y ≡ right-first x y)) ×
             Retained (prepared x y) c × Retained (prepared x y) d × All.A.Split
  verified = different-orders x y , refl , refl , witness

  -- The same independent histories also support a nonempty control.
  -- Expose the two pins as one shared mark and only hits survive.
  module Only = Shared x
  control : Only.P.At.Op x y
  control = reach x y

  cannot-hide : ¬ Only.P.Blind
  cannot-hide blind = moved y (sym (trans (sym (snd control))
    (blind y (flip y) (fst control) (snd control))))

-- Merging the two originally isomorphic proposals fails even a
-- stability test restricted to legal two-step preparations.
premature : ¬ Stable identity swap
premature h = moved false (sym (stable-reflects {identity} {swap} h false))
