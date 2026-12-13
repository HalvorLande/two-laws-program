{-# OPTIONS --safe --cubical --guardedness #-}

module CohesivePilot.Separation where

open import Cubical.Foundations.Prelude hiding (empty; Lift)
open import Cubical.Foundations.Equiv using (_≃_; invEq; retEq)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Foundations.Univalence using (ua; uaβ; ua→; ua→⁻)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Unit.Base using (tt)
open import Cubical.Data.Empty.Base using (⊥; rec)
open import Cubical.Data.Int.Base using (ℤ; pos; negsuc; -_)
open import Cubical.Data.Nat.Base using (zero; suc)
open import CohesivePilot.Guard

-- Object actions suffice for this obstruction. No assertion is made that
-- an arbitrary Tower → Tower satisfies the laws of a modality.
Op : Type₁
Op = Tower → Tower

data Role : Type₀ where
  clock spatial : Role

module Pilot (δ : Probes) where
  open Test δ

  role : Role → Op
  role clock   = N
  role spatial = P

  -- A single component, at a single stage, rules out even an equivalence
  -- of values. It therefore also rules out a natural equivalence.
  distinguishes : at (N empty) 0 ≃ at (P empty) 0 → ⊥
  distinguishes e = fst e tt (origin δ 0)

  separated : N ≡ P → ⊥
  separated p = transport (cong (λ F → at (F empty) 0) p) tt (origin δ 0)

  reflect : (r s : Role) → role r ≡ role s → r ≡ s
  reflect clock clock _ = refl
  reflect clock spatial p = rec (separated p)
  reflect spatial clock p = rec (separated (sym p))
  reflect spatial spatial _ = refl

  -- A loop on a bare carrier, and a loop on that carrier decorated by an
  -- operation for each direction, are different pieces of data.
  module Assignment {X Y : Type₀} (e : X ≃ Y)
                    (left : X → Role) (right : Y → Role) where
    L : X → Op
    L x = role (left x)
    R : Y → Op
    R y = role (right y)

    Lift : Type₁
    Lift = PathP (λ i → ua e i → Op) L R

    Preserves : Type₀
    Preserves = (x : X) → left x ≡ right (fst e x)

    -- Exact criterion in this two-role model. These are implications
    -- between existence claims, with no claim of unique lifted paths.
    necessary : Lift → Preserves
    necessary p x = reflect (left x) (right (fst e x))
      (ua→⁻ {e = e} {B = λ _ → Op} {f₀ = L} {f₁ = R} p x)

    sufficient : Preserves → Lift
    sufficient h = ua→ {e = e} {B = λ _ → Op} {f₀ = L} {f₁ = R}
      (λ x → cong role (h x))

  -- If the decoration moves too, EVERY change of presentation lifts.
  -- This is covariance between two frames, not a fixed-frame symmetry.
  sibling : {X Y : Type₀} (e : X ≃ Y) (tag : X → Role) →
    Assignment.Lift e tag (λ y → tag (invEq e y))
  sibling e tag =
    Assignment.sufficient e tag (λ y → tag (invEq e y))
      (λ x → cong tag (sym (retEq e x)))

  -- Even an entire family of rotations acts without obstruction when the
  -- clock and spatial probe are attached to independent roles. The rotation
  -- changes the carrier only. This holds for any parameter object J.
  Environment : Type₁
  Environment = Type₀ × (Role → Op)

  independent : {J X : Type₀} (r : J → X ≃ X) (j : J) →
    Path Environment (X , role) (X , role)
  independent r j i = ua (r j) i , role

  independent-action : {J X : Type₀} (r : J → X ≃ X) (j : J) (x : X) →
    transport (cong fst (independent r j)) x ≡ fst (r j) x
  independent-action r j = uaβ (r j)

  -- This stronger premise really would collapse the distinction. A curve
  -- c : J → X alone supplies no term of type c start ≡ c end.
  identity-obstruction : {X : Type₀} (F : X → Op) (t s : X) →
    F t ≡ N → F s ≡ P → t ≡ s → ⊥
  identity-obstruction F t s a b p =
    separated (sym a ∙ cong F p ∙ b)

  -- If only the ENDPOINT equivalence is given, the extra premise is lift.
  -- We state the obstruction for an arbitrary assignment, even one not
  -- specified by discrete role tags on all the other directions.
  fixed-frame-obstruction : {X : Type₀} (e : X ≃ X)
    (F : X → Op) (t s : X) → fst e t ≡ s → F t ≡ N → F s ≡ P →
    PathP (λ i → ua e i → Op) F F → ⊥
  fixed-frame-obstruction e F t s move a b liftF =
    separated (sym a ∙ moved ∙ cong F move ∙ b)
    where
    moved : F t ≡ F (fst e t)
    moved = ua→⁻ {e = e} {B = λ _ → Op} {f₀ = F} {f₁ = F} liftF t

  -- Algebraic endpoint of the standard quarter turn of the first two
  -- coordinates. Only the involution and zero are needed here. The
  -- statement is polymorphic in scalars. No smooth SO(4) is postulated.
  module QuarterTurn (R : Type₀) (neg : R → R) (z u : R)
                     (twice : (x : R) → neg (neg x) ≡ x)
                     (at-zero : neg z ≡ z) where
    V = R × R × R × R

    forward inverse : V → V
    forward (a , b , c , d) = neg b , a , c , d
    inverse (a , b , c , d) = b , neg a , c , d

    rotation : V ≃ V
    rotation = isoToEquiv (iso forward inverse
      (λ { (a , b , c , d) i → twice a i , b , c , d })
      (λ { (a , b , c , d) i → a , twice b i , c , d }))

    t s : V
    t = u , z , z , z
    s = z , u , z , z

    moves : fst rotation t ≡ s
    moves i = at-zero i , u , z , z

    -- The carrier actually moves the designated vector under univalence.
    rotates : transport (ua rotation) t ≡ s
    rotates = uaβ rotation t ∙ moves

    -- The loop of the independent environment exists simultaneously
    -- with N ≠ P. There is no need to assign a clock to any vector.
    allowed : Path Environment (V , role) (V , role)
    allowed i = ua rotation i , role

    blocked : (F : V → Op) → F t ≡ N → F s ≡ P →
      PathP (λ i → ua rotation i → Op) F F → ⊥
    blocked F = fixed-frame-obstruction rotation F t s moves

-- A closed test of the same endpoint on a coordinate lattice. The
-- lattice only tests the algebra. It is not a discrete model of smooth
-- spacetime, and no smooth time-label function is assumed to exist.
module Lattice where
  involution : (x : ℤ) → - (- x) ≡ x
  involution (pos zero) = refl
  involution (pos (suc n)) = refl
  involution (negsuc n) = refl

  δ = fixed ℤ (pos 0)
  open Pilot δ
  open QuarterTurn ℤ (-_) (pos 0) (pos 1) involution refl

  tag : V → Role
  tag (pos zero , _) = spatial
  tag (pos (suc _) , _) = clock
  tag (negsuc _ , _) = clock

  -- Both legs are inhabited in the premise of the obstruction.
  moves-axis : transport (ua rotation) t ≡ s
  moves-axis = rotates

  fixed-impossible : Assignment.Lift rotation tag tag → ⊥
  fixed-impossible = blocked (λ x → role (tag x)) refl refl

  moved-possible : Assignment.Lift rotation tag (λ y → tag (invEq rotation y))
  moved-possible = sibling rotation tag

  -- Transporting a vector around a loop of its carrier is not a path
  -- between those two vectors in the fixed carrier.
  no-identity : t ≡ s → ⊥
  no-identity = identity-obstruction (λ x → role (tag x)) t s refl refl
