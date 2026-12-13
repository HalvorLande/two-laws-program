{-# OPTIONS --safe --without-K #-}

module Wall1.ActionSquares where

open import Agda.Builtin.Equality using (_≡_; refl)
open import LawV2.SelfContainmentGenerativity using (cong; sym; trans; subst; ¬_)
open import Wall1.FirstStep using (Use)
import Wall1.ActionClient as Client

-- There are two different uniformity questions. Acting naturally on
-- a client's predicate F is treated by ActionClient. Here we change the
-- MOTIVE P and ask whether the response compares coherently along h.
-- The paths comparing those two evaluations are extra data.
private
  variable A B : Set

  inverse : {x y z : A} (p : x ≡ z) (q : y ≡ z) →
    trans (trans p (sym q)) q ≡ p
  inverse refl refl = refl

  constant : {x y : A} (b : B) (e : x ≡ y) → cong (λ _ → b) e ≡ refl
  constant b refl = refl

  unit : {x y : A} (e : x ≡ y) → trans e refl ≡ e
  unit refl = refl

  compare : {x y z : A} (a : x ≡ y) (b : y ≡ z) (c : x ≡ z) →
            trans a b ≡ c → a ≡ trans c (sym b)
  compare refl refl .refl refl = refl

-- Keep the entire use operation fixed, including its value away from
-- the point. No equality between function types is used in this module.
module Owner {U : Set} {u : U} (r : Use U u) where
  Family = U → Set
  L : (P : Family) → P u → P u
  L P b = r P b u

  Map : Family → Family → Set
  Map P Q = (z : U) → P z → Q z

  Beta : Set₁
  Beta = (P : Family) (b : P u) → L P b ≡ b

  Square : Set₁
  Square = (P Q : Family) (h : Map P Q) (b : P u) →
            L Q (h u b) ≡ h u (L P b)

  -- Each beta implementation produces its own commuting square.
  induced : Beta → Square
  induced p P Q h b = trans (p Q (h u b)) (sym (cong (h u) (p P b)))

  Coherent : Square → Beta → Set₁
  Coherent n p = (P Q : Family) (h : Map P Q) (b : P u) →
    trans (n P Q h b) (cong (h u) (p P b)) ≡ p Q (h u b)

  exists : (p : Beta) → Coherent (induced p) p
  exists p P Q h b = inverse (p Q (h u b)) (cong (h u) (p P b))

  unique-square : ∀ n p → Coherent n p →
                  ∀ P Q h b → n P Q h b ≡ induced p P Q h b
  unique-square n p ok P Q h b = compare _ _ _ (ok P Q h b)

  -- For each b the constant-in-its-argument endomorphism is obtained
  -- from the common delivered section itself. No new value is picked.
  drop : ∀ P → P u → Map P P
  drop P b z _ = r P b z

  Corner : Set₁
  Corner = (P : Family) (b : P u) → L P (L P b) ≡ L P b

  corner : Square → Corner
  corner n P b = n P P (drop P b) b

  -- The one square that forgets its argument contains the beta proof
  -- at L b. Its other route contains no information about p P b.
  reads : ∀ n p → Coherent n p → ∀ P b → corner n P b ≡ p P (L P b)
  reads n p ok P b = trans (sym (unit e))
    (trans (cong (trans e) (sym (constant (L P b) (p P b)))) (ok P P (drop P b) b))
    where e = corner n P b

  -- With ANY already known equality L b = b, the corner suffices to
  -- recover the specified beta. This does not create an initial equality.
  restore : Corner → Beta → Beta
  restore c witness P b = subst (λ x → L P x ≡ x) (witness P b) (c P b)

  recovers : ∀ n p → Coherent n p → (w : Beta) → ∀ P b →
             restore (corner n) w P b ≡ p P b
  recovers n p ok w P b = trans
    (cong (subst (λ x → L P x ≡ x) (w P b)) (reads n p ok P b))
    (dep (w P b))
    where
    dep : ∀ {x y} (e : x ≡ y) → subst (λ v → L P v ≡ v) e (p P x) ≡ p P y
    dep refl = refl

  -- Only ONE agreement of squares is used for this particular b.
  fixes : ∀ n m p q → Coherent n p → Coherent m q →
          ∀ P b → corner n P b ≡ corner m P b → p P b ≡ q P b
  fixes n m p q a c P b e = subst (λ x → p P x ≡ q P x) (p P b)
    (trans (sym (reads n p a P b)) (trans e (reads m q c P b)))

  module Actions (p q : Beta) (P : Family) (b : P u) where
    code : Beta → L P (L P b) ≡ L P b
    code a = corner (induced a) P b

    exact : code p ≡ code q → p P b ≡ q P b
    exact = fixes (induced p) (induced q) p q (exists p) (exists q) P b

    -- Pointwise at b the converse also follows from the homotopy
    -- triangle, without assuming p and q agree at every other seed.
    collapse : ∀ a → code a ≡ cong (L P) (a P b)
    collapse a = trans (reads (induced a) a (exists a) P b) (triangle a)
      where
      triangle : (w : Beta) → w P (L P b) ≡ cong (L P) (w P b)
      triangle w = Client.Generic.triangle (L P) (w P) (w P) b

    reverse : p P b ≡ q P b → code p ≡ code q
    reverse e = trans (collapse p)
      (trans (cong (cong (L P)) e) (sym (collapse q)))

    split : ∀ (F : P u → Set) v →
      ¬ (subst F (p P b) v ≡ subst F (q P b) v) → ¬ (code p ≡ code q)
    split F v ne e = ne (cong (λ h → subst F h v) (exact e))
