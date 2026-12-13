{-# OPTIONS --safe --cubical --guardedness #-}

module Wall1.RetainPaths where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; idEquiv)
open import Cubical.Foundations.Univalence using (ua; uaβ)
open import Cubical.Data.Bool using (Bool; false; true; notEquiv; false≢true; isSetBool)
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.HITs.SetTruncation using (∥_∥₂; ∣_∣₂; squash₂; rec)

-- Two old operations over the same constant observation. The later
-- test asks whether the image of the chosen position true is true.
-- The bits naming operations and the later input are different roles.
act : Bool → Bool ≃ Bool
act false = idEquiv Bool
act true = notEquiv

old : Bool → Unit
old _ = tt

preserve : ∀ op x → old (fst (act op) x) ≡ old x
preserve op x = refl

hit : Bool → Bool
hit op = fst (act op) true

module Test {ℓ} {C : Type ℓ} (save : Bool → C) where
  Exact : (C → Bool) → Type₀
  Exact read = ∀ op → read (save op) ≡ hit op

  lost : save false ≡ save true → (read : C → Bool) → Exact read → ⊥
  lost p read ok = false≢true (sym (ok true) ∙ cong read (sym p) ∙ ok false)

no-coarse : (read : Unit → Bool) → Test.Exact (λ op → old (hit op)) read → ⊥
no-coarse = Test.lost (λ op → old (hit op)) refl

-- An ordinary set suffices for this whole delayed action. Its elements
-- have different meanings without inducing different paths in the set.
codes-are-set : isSet Bool
codes-are-set = isSetBool

by-code : Test.Exact (λ op → op) hit
by-code op = refl

-- An alternative representation realizes both actions by transport.
-- This is an external universe calculation, not a new public grant.
Loop : Type₁
Loop = Path Type₀ Bool Bool

path : Bool → Loop
path op = ua (act op)

later : (x : Bool) → Loop → Bool
later x p = transport p x

replay : ∀ op x → later x (path op) ≡ fst (act op) x
replay op x = uaβ (act op) x

by-path : Test.Exact path (later true)
by-path op = replay op true

moving : later true (path true) ≡ true → ⊥
moving p = false≢true (sym (by-path true) ∙ p)

distinct : path false ≡ path true → ⊥
distinct p = Test.lost path p (later true) by-path

-- Set-truncating the path *space* keeps enough information to call
-- the recorded operation on any later input, by set elimination.
recorded : Bool → ∥ Loop ∥₂
recorded op = ∣ path op ∣₂

run : Bool → ∥ Loop ∥₂ → Bool
run x = rec isSetBool (later x)

delayed : ∀ op x → run x (recorded op) ≡ fst (act op) x
delayed op x = replay op x

survive : recorded false ≡ recorded true → ⊥
survive p = Test.lost recorded p (run true) (λ op → delayed op true)

-- If the receipt consists solely of a loop in a set-valued *base*,
-- the loop choices have become equal. No external decoder can fix it.
module Flat {ℓ} {B : Type ℓ} (s : isSet B) (b : B)
            (save : Bool → b ≡ b) where
  impossible : (read : b ≡ b → Bool) → Test.Exact save read → ⊥
  impossible = Test.lost save (s b b _ _)

down : Bool → ∣ Bool ∣₂ ≡ ∣ Bool ∣₂
down op = cong ∣_∣₂ (path op)

no-base-replay : (read : ∣ Bool ∣₂ ≡ ∣ Bool ∣₂ → Bool) →
                 Test.Exact down read → ⊥
no-base-replay = Flat.impossible squash₂ ∣ Bool ∣₂ down

-- A loop on the old carrier need not lift to a self-comparison
-- preserving a new point. It does lift if the point moves too.
pointed : (p : Loop) → (a b : Bool) → Type₀
pointed p a b = PathP (λ i → p i) a b

fixed-impossible : pointed (path true) true true → ⊥
fixed-impossible p = moving (fromPathP p)

changes-mark : pointed (path true) true false
changes-mark = toPathP (by-path true)

-- A global scalar observation on a family respects every transported
-- argument. The separating test therefore needs the later reference.
module Scalar {B : Type₁} (D : B → Type₀) (read : (b : B) → D b → Bool)
              (b : B) where
  invisible : (p : b ≡ b) (z : D b) →
              read b z ≡ read b (transport (cong D p) z)
  invisible p z i = read (p i) (carried i)
    where
    carried : PathP (λ j → D (p j)) z (transport (cong D p) z)
    carried = toPathP refl
