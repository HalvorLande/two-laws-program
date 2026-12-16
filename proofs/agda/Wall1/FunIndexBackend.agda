{-# OPTIONS --safe --without-K #-}

module Wall1.FunIndexBackend where

-- Work with the actual backend expressions and both of the existing
-- conversion relations. A may itself depend on the surrounding names.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.GenericSubstitutionNaturality
open import LawV2.SelfContainmentGenerativity using (_⊎_; inl; inr)
open import Wall1.ReflectBackend using (Lookup; _×_; family)
open import Wall1.ReflectReduction using (Strict)
open import Wall1.CompositionSyntax using (up; under)
open import Wall1.ReadoutReceiptObservation using (const; constant)
open import Wall1.ReadoutReceiptExample using (use-at)
open import Wall1.ReflectAssignment using (app-cong)
import Wall1.ReflectReduction as R
import Wall1.SpecializeDiamond as S
import Wall1.ConsumerSyntax as K
import Wall1.TransportJoin as J
import Wall1.TransportCongruence as G
open K using (Step; Steps; stock; plus-compute; done; more; ap₁; ap₂; use)
module W = K.Access K.wrapped

private variable
  V X : Set
  i : K.Theory
  L : Lookup V
  A B z z′ x x′ y y′ u v a b : KTm V

arrow : KTm V → KTm V
arrow A = k-pi A k-unit-ty

F : KTm V → KTm V
F = const k-unit-ty ∘ arrow

d : KTm V → KTm V → KTm V → KTm V
d A z y = k-app (use (F A) (k-lam A k-unit) z) y

C : KTm V → KTm V → KTm V → KTm V → KTm V
C A z x y = use (const k-unit-ty A) x (d A z y)

-- The hypotheses on A, x, y, z are all stock judgments. No extra
-- opaque operation is used as a primitive readout.
constant-use : Strict L B (k-sort 0) → Strict L x B → Strict L z k-unit-ty →
               Strict L (use (const k-unit-ty B) x z) B
constant-use {B = B} {z = z} h p q = R.change (use-at
  (R.lam (R.owner S.same) (R.wk h) S.same)
  (R.change p (S.back (constant k-unit-ty B k-unit))) q)
  (constant k-unit-ty B z)

d-ok : Strict L A (k-sort 0) → Strict L z k-unit-ty → Strict L y A →
       Strict L (d A z y) k-unit-ty
d-ok h q r = R.app (constant-use (R.pi h (R.owner S.same) S.same)
  (R.lam h (R.point S.same) S.same) q) r S.same

C-ok : Strict L A (k-sort 0) → Strict L z k-unit-ty → Strict L x A → Strict L y A →
       Strict L (C A z x y) A
C-ok h q p r = constant-use h p (d-ok h q r)

-- Wrapped calls in the larger grammar of ConsumerSyntax. The
-- witnesses only need pi, lam, app, Unit and complete wrapped calls.
d-public : W.OK A → W.OK z → W.OK y → W.OK (d A z y)
d-public h q r = W.app (W.call K.body
  (W.lam W.unitTy (W.rename-ok free (W.pi h W.unitTy))) (W.lam h W.point) q) r

C-public : W.OK A → W.OK z → W.OK x → W.OK y → W.OK (C A z x y)
C-public h q p r = W.call K.body (W.lam W.unitTy (W.rename-ok free h)) p (d-public h q r)

d-map : (σ : Sub V X) → ∀ A z y →
  subst σ (d A z y) ≡ d (subst σ A) (subst σ z) (subst σ y)
d-map σ A z y rewrite under σ (arrow A) = refl

C-map : (σ : Sub V X) → ∀ A z x y →
  subst σ (C A z x y) ≡ C (subst σ A) (subst σ z) (subst σ x) (subst σ y)
C-map σ A z x y rewrite d-map σ A z y | under σ A = refl

-- A proof of agreement with the point suffices. We use confluence,
-- with no normalization assumption on A or the instantiated terms.
d-point : z J.≈ k-unit → d A z y J.≈ k-unit
d-point h = J.via (G.apps (G.apps J.same h) J.same)
  (J.forward (more (ap₁ (K.compute refl)) (more K.beta done)))

C-point : z J.≈ k-unit → C A z x y J.≈ x
C-point h = J.via (G.apps J.same (d-point h))
  (J.forward (more (K.compute refl) done))

-- Inspect a common reduct without reducing either input to a normal
-- form. There are only three possible shapes of the readout. While
-- its inner E has not fired the index and payload are recoverable.
-- After that step a constant lambda or its result remains.
snoc : Steps i a u → Step i u v → Steps i a v
snoc done s = more s done
snoc (more t ts) s = more t (snoc ts s)

data Read {V : Set} (i : K.Theory) (z y : KTm V) : KTm V → Set where
  open-d : ∀ {p A z′ y′} → Steps i z z′ → Steps i y y′ →
           Read i z y (k-app (use p (k-lam A k-unit) z′) y′)
  fired : ∀ {A a} → i ≡ plus-compute → Steps i z k-unit →
          Read i z y (k-app (k-lam A k-unit) a)
  erased : i ≡ plus-compute → Steps i z k-unit → Read i z y k-unit

read-step : Read i z y u → Step i u v → Read i z y v
read-step (open-d p q) (ap₁ (K.compute e)) = fired e p
read-step (open-d p q) (ap₁ (ap₁ (ap₁ (ap₁ ()))))
read-step (open-d p q) (ap₁ (ap₁ (ap₁ (ap₂ _)))) = open-d p q
read-step (open-d p q) (ap₁ (ap₁ (ap₂ (K.lam₁ _)))) = open-d p q
read-step (open-d p q) (ap₁ (ap₁ (ap₂ (K.lam₂ ()))))
read-step (open-d p q) (ap₁ (ap₂ s)) = open-d (snoc p s) q
read-step (open-d p q) (ap₂ s) = open-d p (snoc q s)
read-step (fired e p) K.beta = erased e p
read-step (fired e p) (ap₁ (K.lam₁ _)) = fired e p
read-step (fired e p) (ap₁ (K.lam₂ ()))
read-step (fired e p) (ap₂ _) = fired e p
read-step (erased e p) ()

read-steps : Read i z y u → Steps i u v → Read i z y v
read-steps r done = r
read-steps r (more s ss) = read-steps (read-step r s) ss

-- At the outer eliminator a constructor step also requires the
-- index to have reached the point. No conclusion about reduction
-- inside the method is needed once that occurs.
data Pick {V : Set} (i : K.Theory) (z x y : KTm V) : KTm V → Set where
  hold : ∀ {p a b} → Steps i x a → Read i z y b → Pick i z x y (use p a b)
  gone : ∀ {t} → i ≡ plus-compute → Steps i z k-unit → Pick i z x y t

pick-step : Pick i z x y u → Step i u v → Pick i z x y v
pick-step (hold p (erased e h)) (K.compute _) = gone e h
pick-step (hold p r) (ap₁ (ap₁ (ap₁ ())))
pick-step (hold p r) (ap₁ (ap₁ (ap₂ _))) = hold p r
pick-step (hold p r) (ap₁ (ap₂ s)) = hold (snoc p s) r
pick-step (hold p r) (ap₂ s) = hold p (read-step r s)
pick-step (gone e h) _ = gone e h

pick-steps : Pick i z x y u → Steps i u v → Pick i z x y v
pick-steps r done = r
pick-steps r (more s ss) = pick-steps (pick-step r s) ss

view-d : Steps i (d A z y) u → Read i z y u
view-d = read-steps (open-d done done)

view-C : Steps i (C A z x y) u → Pick i z x y u
view-C = pick-steps (hold done (open-d done done))

-- Stock conversion never computes E, even at the point. Recover all
-- inputs at once, regardless of their shape or the carrier.
d-stock-all : d A z y S.≈ d B z′ y′ → (z S.≈ z′) × (y S.≈ y′)
d-stock-all (S.meet _ p q) with view-d (S.to-stock p) | view-d (S.to-stock q)
... | open-d a b | open-d c e =
  S.meet _ (S.from-stock a) (S.from-stock c) , S.meet _ (S.from-stock b) (S.from-stock e)

C-stock-all : C A z x y S.≈ C B z′ x′ y′ → (z S.≈ z′) × (x S.≈ x′) × (y S.≈ y′)
C-stock-all (S.meet _ p q) with view-C (S.to-stock p) | view-C (S.to-stock q)
... | hold l (open-d a b) | hold r (open-d c e) =
  S.meet _ (S.from-stock a) (S.from-stock c) , S.meet _ (S.from-stock l) (S.from-stock r) ,
  S.meet _ (S.from-stock b) (S.from-stock e)

d-stock : d A z y S.≈ d A z y′ → y S.≈ y′
d-stock e = snd (d-stock-all e)

C-stock : C A z x y S.≈ C A z x′ y′ → (x S.≈ x′) × (y S.≈ y′)
C-stock e = snd (C-stock-all e)

-- At arbitrary possibly different indices the readout reflects the
-- index too, even with the constructor equation. It loses the payload
-- precisely in the point class.
d-all : d A z y J.≈ d B z′ y′ → (z J.≈ z′) × ((z J.≈ k-unit) ⊎ (y J.≈ y′))
d-all (J.join _ p q) with view-d p | view-d q
... | open-d a b | open-d c e = J.join _ a c , inr (J.join _ b e)
... | fired _ a | fired _ c = J.join _ a c , inl (J.forward a)
... | erased _ a | erased _ c = J.join _ a c , inl (J.forward a)

d-exact : d A z y J.≈ d A z y′ → (z J.≈ k-unit) ⊎ (y J.≈ y′)
d-exact e = snd (d-all e)

d-agree : (z J.≈ k-unit) ⊎ (y J.≈ y′) → d A z y J.≈ d A z y′
d-agree (inl h) = J.via (d-point h) (J.back (d-point h))
d-agree (inr h) = G.apps J.same h

d-build : (z J.≈ z′) × ((z J.≈ k-unit) ⊎ (y J.≈ y′)) → d A z y J.≈ d A z′ y′
d-build (h , k) = J.via (d-agree k) (G.apps (G.apps J.same h) J.same)

private
  parts : C A z x y J.≈ C A z x′ y′ → (z J.≈ k-unit) ⊎ ((x J.≈ x′) × (y J.≈ y′))
  parts (J.join _ p q) with view-C p | view-C q
  ... | gone _ a | _ = inl (J.forward a)
  ... | hold _ _ | gone _ a = inl (J.forward a)
  ... | hold l (open-d a b) | hold r (open-d c e) = inr (J.join _ l r , J.join _ b e)
  ... | hold _ (fired _ a) | hold _ (fired _ _) = inl (J.forward a)
  ... | hold _ (erased _ a) | hold _ (erased _ _) = inl (J.forward a)

C-exact : C A z x y J.≈ C A z x′ y′ → (x J.≈ x′) × ((z J.≈ k-unit) ⊎ (y J.≈ y′))
C-exact e with parts e
... | inl h = J.via (J.back (C-point h)) (J.via e (C-point h)) , inl h
... | inr (h , k) = h , inr k

C-agree : (x J.≈ x′) × ((z J.≈ k-unit) ⊎ (y J.≈ y′)) → C A z x y J.≈ C A z x′ y′
C-agree (h , k) = G.apps (G.apps J.same h) (d-agree k)
