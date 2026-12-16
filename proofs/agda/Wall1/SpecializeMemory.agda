{-# OPTIONS --safe --without-K #-}

module Wall1.SpecializeMemory where

-- An exact intermediate case. With a dependent lambda as the image
-- family, the new request reveals which inputs were frozen. It cannot
-- reveal bare versus expanded presentations at the other positions.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List as L using (List)
open import LawV2.GenericSubstitutionNaturality hiding (Fin; fzero; fsuc)
open import LawV2.SelfContainmentGenerativity using (Fin; _≤_; Injective)
open import Wall1.SpecializeDiamond hiding (move)
open import Wall1.SpecializeMaps
open import Wall1.SpecializeChain hiding (read)
open import Wall1.SpecializeCode hiding (decode; back)
import Wall1.SpecializeCode as B
import Wall1.SpecializeFiber as F
import Wall1.SpecializeChange as H
import Wall1.SpecializeLoss as S
import Wall1.SpecializeInspect as I
import Wall1.ConsumerSyntax as K

private variable
  V W : Set
  n k : Nat

-- A binary record plus the visible frozen positions.
save : Word direct n → Word wrapped n
save [] = []
save (raw ∷ w) = move ∷ save w
save (move ∷ w) = hold ∷ save w
save (hold ∷ w) = hold ∷ save w

blind : Word wrapped n → Word direct n
blind [] = []
blind (move ∷ w) = raw ∷ blind w
blind (hold ∷ w) = move ∷ blind w

undo : (w : Word wrapped n) → save (blind w) ≡ w
undo [] = refl
undo (move ∷ w) = cong (move ∷_) (undo w)
undo (hold ∷ w) = cong (hold ∷_) (undo w)

read : Word wrapped n → List (Atom W) → Word direct n
read [] _ = []
read {W = W} (move ∷ w) L.[] = raw ∷ read {W = W} w L.[]
read {W = W} (hold ∷ w) L.[] = move ∷ read {W = W} w L.[]
read (move ∷ w) (x L.∷ xs) = raw ∷ read w xs
read (hold ∷ w) (x L.∷ xs) with I.frozen (motive x)
... | true = hold ∷ read w xs
... | false = move ∷ read w xs

module Middle {V W : Set} (p : V) (b : KTm V) (ok : Normal b)
              (σ : Sub V W) (t : KTm (Lift W)) (nt : Normal t)
              (changes : t ≡ H.project t → K.Empty)
              (specified : σ p ≈ k-lam k-unit-ty t) (m : Image (subst σ b)) where
  module D = H.Body t nt
  module O = F.Fixed p direct
  module A = S.After p direct b ok σ (image D.h (D.normal false) specified) m (S.partial t nt changes)

  -- At fixed length the first n calls of the normalized start are
  -- exactly the reissued list. A pending method remains untouched.
  private
    len : ∀ (w : Word direct n) → count (map-list (send σ) (O.packets-of w b)) ≡ n
    len [] = refl
    len (d ∷ w) = cong suc (len w)

    prefix : (w : Word direct n) → A.computed w ≡ take n (nf (A.start w))
    prefix w = cong (λ j → take j (nf (A.start w)))
      (trans (length (A.start w) m (push σ (O.valid w ok))) (len w))

    law : (w : Word direct n) → read (save w) (take n (nf (A.start w))) ≡ w
    law [] = refl
    law (raw ∷ w) = cong (raw ∷_) (law w)
    law (move ∷ w) rewrite I.depends {t = t} changes = cong (move ∷_) (law w)
    law (hold ∷ w) rewrite I.closed t = cong (hold ∷_) (law w)

  enough : (w : Word direct n) →
    read (B.decode wrapped n (encode (save w))) (A.computed w) ≡ w
  enough w rewrite round (save w) | prefix w = law w

  same-input : ∀ (w z : Word wrapped n) → A.key (blind w) ≡ A.key (blind z)
  same-input [] [] = refl
  same-input (move ∷ w) (move ∷ z) = cong (false L.∷_) (same-input w z)
  same-input (move ∷ w) (hold ∷ z) = cong (false L.∷_) (same-input w z)
  same-input (hold ∷ w) (move ∷ z) = cong (false L.∷_) (same-input w z)
  same-input (hold ∷ w) (hold ∷ z) = cong (false L.∷_) (same-input w z)

  minimum : (send′ : Word direct n → Fin k) →
            (read′ : Fin k → List (Atom W) → KTm V) →
            (∀ w → read′ (send′ w) (A.computed w) ≈ O.build w b) → size wrapped n ≤ k
  minimum {n} send′ read′ e = lower (λ w → send′ (blind w)) inj
    where
    inj : Injective (λ (w : Word wrapped n) → send′ (blind w))
    inj {w} {z} q = trans (sym (undo w)) (trans (cong save eq) (undo z))
      where
      packets-eq = A.same-list (blind w) (blind z) (same-input w z)
      eq = O.injective b (unique (O.clean-start (blind w) ok) (O.clean-start (blind z) ok)
        (via (back (e (blind w))) (via (by-eq (cong₂ read′ q packets-eq)) (e (blind z)))))
