{-# OPTIONS --safe --without-K #-}

module Wall1.ForkAntichain where

-- 2^n mutually incomparable maps, with the same method telescope
-- and the same observation on histories. The rightmost leaf stays
-- live. Each left leaf can be live or pinned independently.
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
open import LawV2.GenericSubstitutionNaturality hiding (Fin)
open import LawV2.SelfContainmentGenerativity using (Fin; _≤_; z≤n; s≤s)
open import Wall1.ForkView
open import Wall1.ForkTree
open import Wall1.ForkFactor using (Slot; P; m; Factor; family; invert)
open import Wall1.ForkViewActual using (read-start)
open import Wall1.ForkViewSeparation using (module At)
open import Wall1.SpecializeInspect using (check; yes; no)
open import Wall1.SpecializeChange using (project)
open import Wall1.ConsumerSyntax using (Empty)

private variable
  n k : Nat
  a b : Tree

leaf : Digit wrapped → Tree
leaf move = hole
leaf hold = point

spine : Word wrapped n → Tree
spine [] = hole
spine (d ∷ x) = fork (leaf d) (spine x)

shape : Nat → Tree
shape zero = point
shape (suc n) = fork point (shape n)

pinned : (x : Word wrapped n) → spine x [ point ] ≡ shape n
pinned [] = refl
pinned (move ∷ x) = cong (fork point) (pinned x)
pinned (hold ∷ x) = cong (fork point) (pinned x)

private
  branch : ∀ {a b c d} → fork a b ≡ fork c d → b ≡ d
  branch refl = refl

  distinguish : (x y : Word wrapped n) → spine x ≡ spine y → x ≡ y
  distinguish [] [] e = refl
  distinguish (move ∷ x) (hold ∷ y) ()
  distinguish (hold ∷ x) (move ∷ y) ()
  distinguish (move ∷ x) (move ∷ y) e = cong (move ∷_) (distinguish x y (branch e))
  distinguish (hold ∷ x) (hold ∷ y) e = cong (hold ∷_) (distinguish x y (branch e))

  depth : Tree → Nat
  depth point = zero
  depth hole = zero
  depth (fork a b) = suc (depth b)

  height : (x : Word wrapped n) → depth (spine x) ≡ n
  height [] = refl
  height (d ∷ x) = cong suc (height x)

  more : ∀ {x y} → x ≤ y → x ≤ suc y
  more z≤n = z≤n
  more (s≤s h) = s≤s (more h)

  smaller : ∀ {x} → suc x ≤ x → Empty
  smaller (s≤s h) = smaller h

  impossible : {A : Set} → Empty → A
  impossible ()

  -- Follow the rightmost live occurrence. The copy of the input
  -- tree at that occurrence cannot fit in a proper right subtree.
  too-long : ∀ t (y : Word wrapped n) → suc n ≤ depth t → Builds t (spine y) → Empty
  too-long .hole [] () copy
  too-long _ (d ∷ y) h copy rewrite height y = smaller h
  too-long t (d ∷ y) h (node l r) = too-long t y (more-left h) r
    where
    more-left : ∀ {x y} → suc x ≤ y → x ≤ y
    more-left (s≤s h) = more h

  rigid : ∀ t (y : Word wrapped n) → depth t ≡ n → Builds t (spine y) → t ≡ spine y
  rigid _ [] _ copy = refl
  rigid _ (d ∷ y) _ copy = refl
  rigid t (d ∷ y) e (node l r) = impossible (too-long t y (eq-le (sym e)) r)
    where
    eq-le : ∀ {x y} → x ≡ y → x ≤ y
    eq-le {zero} refl = z≤n
    eq-le {suc x} refl = s≤s (eq-le {x} refl)

antichain : (x y : Word wrapped n) → Factor (spine x) (spine y) → x ≡ y
antichain x y h = distinguish x y (rigid _ y (height x) (invert h))

numbered : ∀ n (i j : Fin (size wrapped n)) →
           Factor (spine (decode wrapped n i)) (spine (decode wrapped n j)) → i ≡ j
numbered n i j h = trans (sym (back wrapped n i))
  (trans (cong encode (antichain _ _ h)) (back wrapped n j))

private
  arg : ∀ {V} {a b c d : KTm V} → k-app a b ≡ k-app c d → b ≡ d
  arg refl = refl

  live : (x : Word wrapped n) → pat {Slot} (spine x) ≡ project (pat (spine x)) → Empty
  live [] ()
  live (d ∷ x) e = live x (arg e)

plan : (r : Profile) (x : Word wrapped n) (k : Nat) → At.plan (spine x) r k ≡ uniform split k
plan r x k with check (k-app (k-var (free P)) (pat (spine x)))
... | yes e = impossible (live x (arg e))
... | no _ = refl

module Reader (r : Profile) (x y : Word wrapped n) where
  module X = At (spine x) r
  module Y = At (spine y) r

  recode : (k : Nat) → KTm Slot → KTm Slot
  recode k t = Y.result (read-start r k t)

  recovers : (w : Word r k) → recode k (X.result w) ≡ Y.result w
  recovers {k} w = trans (cong Y.result (X.read-result w))
    (trans (cong (λ p → Y.result (see p w)) (trans (plan r x k) (sym (plan r y k)))) (Y.render w))
