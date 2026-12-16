{-# OPTIONS --safe --without-K #-}

module Wall1.FunIndexClosedExamples where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Sigma using (_,_)
open import LawV2.GenericSubstitutionNaturality
open import Wall1.TransportJoin using (_≈_; same; via; back; stock)
open import Wall1.TransportCongruence using (apps; by-eq)
open import Wall1.FunIndexClosedSyntax
open import Wall1.FunIndexClosed
open import Wall1.FunIndexClosedCalls using (Binary; module Selector; module Tests)
open import Wall1.FunIndexClosedHead using (beta)
open import Wall1.ReadoutReceiptObservation using (const; constant)
import Wall1.SpecializeDiamond as S
import Wall1.FunIndexBackend as B
import Wall1.CompositionSyntax as C
import Wall1.ConsumerSyntax as K

private variable
  V W : Set
  Γ : Context V
  T x y z : KTm V

-- Use the very expressions of the stock-checked backend probe.
fixed : Der Γ x T → Der Γ z k-unit-ty →
        Der Γ (K.use (const k-unit-ty T) x z) T
fixed {x = x} {T = T} {z = z} d e = conv
  (use _ (conv d (back (stock (constant k-unit-ty T k-unit)))) e)
  (stock (constant k-unit-ty T z))

readout : Form Γ T → Der Γ z k-unit-ty → Der Γ y T →
          Der Γ (B.d T z y) k-unit-ty
readout h p d = app (fixed (lam h point) p) d

selector : Form Γ T → Der Γ z k-unit-ty → Der Γ x T → Der Γ y T →
           Der Γ (B.C T z x y) T
selector h p d e = fixed d (readout h p e)

-- r 0 is the point. Higher r n are stock-opaque composite indices.
r : Nat → KTm V
r zero = k-unit
r (suc n) = K.use (const k-unit-ty k-unit-ty) (r n) k-unit

index : ∀ n → Der Γ (r n) k-unit-ty
index zero = point
index (suc n) = fixed (index n) point

stable : ∀ (σ : Sub V W) n → subst σ (r n) ≡ r n
stable σ zero = refl
stable σ (suc n) rewrite stable σ n = refl

module Closed (I : Set) where
  function : Nat → KTm (Name I)
  function n = k-lam A (k-lam (C.up A)
    (B.C (C.up (C.up A)) (r n) (C.up C.here) C.here))

  checks : ∀ n → Der prefix (function n) Binary
  checks n = lam (at point) (lam (at point)
    (selector (at point) (index n) (var (_ , S.same , S.same)) (var S.same)))

  -- Determine the actual code of the saturated higher-order term
  -- without relying on evaluation of its proof of computability.
  open Tests I hiding (checks)
  private
    exposure : ∀ n → sample (function n) ≈ label (free bound)
    exposure n = via (apps beta same) (via beta (B.C-point
      (via (by-eq law) (Answers.point-only _ (index n)))))
      where
      up₂ : Sub (Name I) (Name (Lift (Lift I)))
      up₂ = send (λ i → free (free i))
      X = label {Lift (Lift I)} (free bound)
      Y = label {Lift (Lift I)} bound
      law = trans (cong (C.cut Y) (cong (subst (lift-sub (C.one X))) (stable (lift-sub (lift-sub up₂)) n)))
        (trans (cong (C.cut Y) (stable (lift-sub (C.one X)) n)) (stable (C.one Y) n))

  first-input : ∀ n → Selector.choice (checks n) ≡ free bound
  first-input n = Answers.separate _ (via (back (reads (checks n))) (exposure n))

  proj : ∀ n → Equal (function n) (code (free bound))
  proj n = complete (checks n) (Tests.checks I (free bound))
    (trans (first-input n) (sym (onto (free bound))))

-- The first component of the resulting pair uses the argument.
-- The second component has a type depending on the first. The function type is
-- (z : U) → Σ (a : U) P(a), with result (z , E(P,v,z)).
module Dependent (I : Set) (v : I) where
  Tm = KTm (Name I)
  Q = k-var {Name I} P

  package : Tm
  package = k-sigma k-unit-ty (k-app (C.up Q) C.here)

  section : Tm
  section = k-lam k-unit-ty (k-pair (C.up package) C.here
    (K.use (C.up Q) (C.up (label v)) C.here))

  checks : Der prefix section (k-pi k-unit-ty (C.up package))
  checks = lam unit (pair (sig unit (at (var S.same)))
    (var S.same) (use _ (var (_ , available , S.same)) (var S.same)))

  data-at : ∀ {z : Tm} → Der prefix z k-unit-ty →
    Der prefix (k-snd (k-app section z)) (k-app Q (k-fst (k-app section z)))
  data-at d = second (app checks d)

  data-here : ∀ {z : Tm} → Der prefix z k-unit-ty →
    Der prefix (k-snd (k-app section z)) A
  data-here d = along (k-app (C.up Q) C.here) (first (app checks d)) point (data-at d)

  result : ∀ {z : Tm} (d : Der prefix z k-unit-ty) →
           k-snd (k-app section z) ≈ label (Answers.origin I (data-here d))
  result d = Answers.result I (data-here d)

  -- Read a dependent pair at its own first component. Here the
  -- codomain in the function type itself varies with the argument.
  reader : Tm
  reader = k-lam package (k-snd C.here)

  reader-checks : Der prefix reader
    (k-pi package (k-app (C.up Q) (k-fst C.here)))
  reader-checks = lam (sig unit (at (var S.same))) (second (var S.same))

  outcome : ∀ {z : Tm} → Der prefix z k-unit-ty →
            k-app reader (k-app section z) ≈ label v
  outcome d = via beta (via (Wall1.TransportCongruence.respect K.pr₂ beta)
    (via (Wall1.TransportJoin.forward (K.more K.sndβ K.done))
      (via (apps same (Answers.point-only I d))
           (Wall1.TransportJoin.forward (K.more (K.compute refl) K.done)))))
