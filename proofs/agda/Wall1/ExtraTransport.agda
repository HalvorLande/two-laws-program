{-# OPTIONS --safe --cubical --guardedness #-}

module Wall1.ExtraTransport where

-- Local test for an action along f. We do not assume this projection
-- extends to a natural jet on all types or is a sealed activation.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; idEquiv; compEquiv)
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Foundations.Transport using (substComposite)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Sigma.Properties using (≃-×)
open import Cubical.Data.Bool.Base using (Bool; false; true; _⊕_)
open import Cubical.Data.Bool.Properties using (⊕-invol; isEquiv-⊕; false≢true; not≢const)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.HITs.S1.Base using (S¹; base; loop)
open import Wall1.FixedJet using (cover; flips)
open import Wall1.Connection using (Connection)
open Connection using (move; unit; hol)

B : Type₀
B = S¹ × Bool

f : B → S¹
f = fst

P : B → Type₀
P x = cover (f x) × Bool

start end : B
start = base , false
end = base , true

cross : f start ≡ f end
cross = refl

no-base-path : start ≡ end → ⊥
no-base-path p = false≢true (cong snd p)

-- The requested extension cannot work simultaneously for all families.
-- Testing the path family at the source would give a forbidden base path.
no-all-families :
  ((Q : B → Type₀) (x y : B) → f x ≡ f y → Q x ≃ Q y) → ⊥
no-all-families op = no-base-path (fst (op (λ z → start ≡ z) start end cross) refl)

private
  shift : Bool → Bool ≃ Bool
  shift b = (b ⊕_) , isEquiv-⊕ b

-- A choice of coordinates for the spare bit in each fiber. Transport
-- on the circle uses the same double cover for every such choice.
by-label : (B → Bool) → Connection f P
move (by-label k) x y p = ≃-× (pathToEquiv (cong cover p)) (compEquiv (shift (k x)) (shift (k y)))
unit (by-label k) x (a , b) i = transportRefl a i , ⊕-invol (k x) b i

composes : (k : B → Bool) (x y z : B) (p : f x ≡ f y) (q : f y ≡ f z) (v : P x) →
           fst (move (by-label k) x z (p ∙ q)) v ≡
           fst (move (by-label k) y z q) (fst (move (by-label k) x y p) v)
composes k x y z p q (a , b) i =
  substComposite cover p q a i , k z ⊕ (⊕-invol (k y) (k x ⊕ b) (~ i))

same-flip : (k : B → Bool) → hol (by-label k) start loop (true , false) ≡ (false , false)
same-flip k i = flips i , ⊕-invol (k start) false i

plain tagged : Connection f P
plain = by-label (λ _ → false)
tagged = by-label snd

different :
  fst (move plain start end cross) (true , false) ≡
  fst (move tagged start end cross) (true , false) → ⊥
different e = false≢true (cong snd e)

-- A vertical automorphism of P. At start it fixes everything. At end
-- it has no fixed points. It is allowed only if the labels are free.
gauge : (x : B) → P x ≃ P x
gauge x = ≃-× (idEquiv (cover (f x))) (shift (snd x))

gauge-involution : (x : B) (v : P x) → fst (gauge x) (fst (gauge x) v) ≡ v
gauge-involution x (a , b) i = a , ⊕-invol (snd x) b i

conjugate : (x y : B) (p : f x ≡ f y) (v : P x) →
  fst (move tagged x y p) v ≡ fst (gauge y) (fst (move plain x y p) (fst (gauge x) v))
conjugate x y p (a , b) = refl

no-invariant-map : (h : P start → P end) →
  ((v : P start) → fst (gauge end) (h v) ≡ h (fst (gauge start) v)) → ⊥
no-invariant-map h natural =
  not≢const (snd (h (true , false))) (cong snd (natural (true , false)))
