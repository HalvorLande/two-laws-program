{-# OPTIONS --safe --without-K #-}

module Wall1.FunIndexBackendTrees where

-- No normalization assumption on the substituted index. A fixed
-- live tree of ordinary Unit eliminators reflects conversion of any
-- two arguments, even if one of them creates new constructor steps.
open import Agda.Builtin.Equality using (refl)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import LawV2.GenericSubstitutionNaturality
open import Wall1.ForkTree using (Tree; point; hole; fork; eval; op; Builds; node; const; copy)
open import Wall1.ForkSyntax using (Live; root; left; right)
open import Wall1.ForkKernels using (classify; open-path; ground)
open import Wall1.TransportJoin using (_≈_; join; same; via; back; forward)
open import Wall1.TransportCongruence using (tree; to-normal; apps)
open import Wall1.TransportPreimage using (split; kept; cut)
open import Wall1.TransportIndex using (closed)
open import Wall1.FunIndexBackend using (d; C; d-point; C-point; d-all; d-build; constant-use)
open import Wall1.ReflectBackend using (Lookup; _×_)
open import Wall1.ReflectReduction using (Strict)
open import LawV2.SelfContainmentGenerativity using (_⊎_; inl; inr)
import Wall1.ReflectReduction as R
import Wall1.SpecializeDiamond as S
import Wall1.ConsumerSyntax as K

private variable
  V : Set
  z w x y y′ A : KTm V
  L : Lookup V
  t a b : Tree

typed : ∀ t → Strict L z k-unit-ty → Strict L (eval t z) k-unit-ty
typed hole h = h
typed point h = R.point S.same
typed (fork a b) h = constant-use (R.owner S.same) (typed a h) (typed b h)

falls : z ≈ k-unit → ∀ t → eval t z ≈ k-unit
falls p t = via (tree t p) (forward (closed t))

erases : Builds point t → eval t z ≈ k-unit
erases copy = same
erases const = same
erases (node p q) = via (apps (apps same (erases p)) (erases q))
  (forward (K.more (K.compute refl) K.done))

requires : Live t → eval t z ≈ k-unit → z ≈ k-unit
requires root h = h
requires (left d) h with split (to-normal (λ ()) h)
... | cut p _ = requires d (forward p)
requires (right d) h with split (to-normal (λ ()) h)
... | cut _ p = requires d (forward p)

private
  project : Builds point b → eval (fork a b) z ≈ eval a z
  project h = via (apps same (erases h)) (forward (K.more (K.compute refl) K.done))

  -- If a reduction contracts the outer node and its right subtree
  -- was live, both arguments must lie in the point class.
  agree : Live b → eval (fork a b) z ≈ eval (fork a b) w →
          eval b z ≈ k-unit → z ≈ w
  agree {b = b} {a = a} d h q = via p
    (back (requires (right d) (via (back h) (falls p (fork a b)))))
    where p = requires d q

  recover : Live b → eval (fork a b) z ≈ eval (fork a b) w → eval b z ≈ eval b w
  recover {b = b} d (join _ p q) with split p | split q
  ... | kept _ r | kept _ s = join _ r s
  ... | cut _ r | _ = tree b (agree d (join _ p q) (forward r))
  ... | kept _ _ | cut _ s = tree b (back (agree d (join _ q p) (forward s)))

injective : Live t → eval t z ≈ eval t w → z ≈ w
injective root h = h
injective (right d) h = injective d (recover d h)
injective (left {s = b} d) h with classify b
... | ground q = injective d (via (back (project q)) (via h (project q)))
... | open-path e = injective e (recover e h)

-- Consequently a live index wrapper has no effect on the criterion
-- for the function-valued readout, even with different actual indices.
read : Live t → d A (eval t z) y ≈ d A (eval t w) y′ →
       (z ≈ w) × ((z ≈ k-unit) ⊎ (y ≈ y′))
read e h with d-all h
... | p , inl q = injective e p , inl (requires e q)
... | p , inr q = injective e p , inr q

write : ∀ t → (z ≈ w) × ((z ≈ k-unit) ⊎ (y ≈ y′)) →
        d A (eval t z) y ≈ d A (eval t w) y′
write t (p , inl q) = d-build (tree t p , inl (falls q t))
write t (p , inr q) = d-build (tree t p , inr q)

closed-d : ∀ t → d A (eval t k-unit) y ≈ k-unit
closed-d t = d-point (forward (closed t))

closed-C : ∀ t → C A (eval t k-unit) x y ≈ x
closed-C t = C-point (forward (closed t))
