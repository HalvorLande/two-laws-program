{-# OPTIONS --safe --cubical --guardedness #-}

module Wall1.FiniteClocks where

-- A single unbounded client is dispensable in LocalClassification.
-- For each positive winding n, a clock on exactly n+1 states suffices.
-- The scheme over clock sizes is unbounded. The other premise (Local)
-- still quantifies over arbitrary small set families, including infinite ones.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv using (_≃_)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Foundations.Univalence using (ua; uaβ)
open import Cubical.Foundations.GroupoidLaws using (rUnit; lUnit; rCancel; lCancel; cong-∙; assoc)
open import Cubical.Foundations.Transport using (substComposite; substSubst⁻)
open import Cubical.Data.Fin using (Fin; fzero; fone; toℕ-injective; isSetFin)
open import Cubical.Data.Fin.Arithmetic using (_+ₘ_; -ₘ_; +ₘ-lUnit; +ₘ-lCancel; +ₘ-rCancel; +ₘ-assoc)
open import Cubical.Data.Nat using (ℕ; zero; suc; znots)
open import Cubical.Data.Nat.Order using (_<_; suc-<; ≤-refl)
open import Cubical.Data.Int using (ℤ; pos; negsuc; _-_; -_; plusMinus; pos0+)
open import Cubical.Data.Empty using (⊥; rec)
import Cubical.HITs.S1.Base as S
open import Cubical.HITs.S1.Properties using (isGroupoidS¹)
open import Wall1.LocalClassification using (Local; Meter; module Recognition)
import Wall1.Involution as Involution
import Cubical.HITs.Delooping.Two.Base as Z

module Clock (n : ℕ) where
  size = suc (suc n)
  State = Fin size

  step : State → State
  step x = fone +ₘ x

  next : (k : ℕ) (h : suc k < size) → step (k , suc-< h) ≡ (suc k , h)
  next k h = toℕ-injective (cong fst (+ₘ-lUnit (suc k , h)))

  tick : State ≃ State
  tick = isoToEquiv (iso step (λ x → (-ₘ fone) +ₘ x)
    (λ x → sym (+ₘ-assoc fone (-ₘ fone) x)
            ∙ cong (_+ₘ x) (+ₘ-rCancel fone) ∙ +ₘ-lUnit x)
    (λ x → sym (+ₘ-assoc (-ₘ fone) fone x)
            ∙ cong (_+ₘ x) (+ₘ-lCancel fone) ∙ +ₘ-lUnit x))

  face : S.S¹ → Type₀
  face S.base = State
  face (S.loop i) = ua tick i

  works : Meter S.base S.loop State step
  works = record { D = face ; sets = S.toPropElim (λ _ → isPropIsSet) isSetFin
                 ; put = λ x → x ; faithful = λ _ _ e → e ; advance = uaβ tick }

-- An old path equation persists under every map, even if the target
-- adds arbitrary new structure. A later client cannot refine that
-- equation back into a distinction on the image of the same return.
module Persistence {A B : Type₀} (j : A → B) {a : A} (r : a ≡ a)
                   (square : r ∙ r ≡ refl) where
  kept : cong j r ∙ cong j r ≡ refl
  kept = sym (cong-∙ j r r) ∙ cong (cong j) square

  twice : {X : Type₀} {step : X → X} →
          Meter (j a) (cong j r) X step → (x : X) → step (step x) ≡ x
  twice {step = step} m x = faithful _ _
    (sym (advance (step x)) ∙ cong (subst D q) (sym (advance x))
    ∙ sym (substComposite D q q (put x))
    ∙ cong (λ t → subst D t (put x)) kept
    ∙ substRefl {B = D} {x = j a} (put x))
    where
    open Meter m
    q = cong j r

  no-three : Meter (j a) (cong j r) (Clock.State 1) (Clock.step 1) → ⊥
  no-three m = znots (sym (cong fst (twice m fzero)))

no-later-three : {B : Type₀} (j : Z.Bℤ₂ → B) →
  Meter (j Z.base) (cong j Z.loop) (Clock.State 1) (Clock.step 1) → ⊥
no-later-three j = Persistence.no-three j Z.loop Involution.Coherent.order-two

module Return {B : Type₀} (b : B) (p : b ≡ b) where
  F : S.S¹ → B
  F S.base = b
  F (S.loop i) = p i

  -- A sufficient condition on positive traversals. Neither a group
  -- presentation nor access to a negative clock reading is requested.
  Unbounded : Type₀
  Unbounded = (n : ℕ) → cong F (S.intLoop (pos (suc n))) ≡ refl → ⊥

  module Infinite (detect : Unbounded) where
    reverse : (q : S.ΩS¹) → S.winding (sym q) ≡ - S.winding q
    reverse q =
      sym (plusMinus (S.winding q) (S.winding (sym q)))
      ∙ cong (_- S.winding q) (sym (S.winding-hom (sym q) q) ∙ cong S.winding (lCancel q))
      ∙ sym (pos0+ (- S.winding q))

    kernel : (q : S.ΩS¹) → cong F q ≡ refl → q ≡ refl
    kernel q h = vanish (S.winding q) refl
      where
      vanish : (z : ℤ) → S.winding q ≡ z → q ≡ refl
      vanish (pos zero) e = sym (S.decodeEncode S.base q) ∙ cong S.intLoop e
      vanish (pos (suc n)) e = rec (detect n
        (cong (cong F) (cong S.intLoop (sym e) ∙ S.decodeEncode S.base q) ∙ h))
      vanish (negsuc n) e = rec (detect n
        (cong (cong F) (cong S.intLoop (sym (reverse q ∙ cong -_ e))
        ∙ S.decodeEncode S.base (sym q)) ∙ cong sym h))

    faithful : (u v : S.ΩS¹) → cong F u ≡ cong F v → u ≡ v
    faithful u v h =
      rUnit u ∙ cong (u ∙_) (sym (lCancel v)) ∙ assoc u (sym v) v
      ∙ cong (_∙ v) (kernel (u ∙ sym v)
        (cong-∙ F u (sym v) ∙ cong (_∙ sym (cong F v)) h ∙ rCancel (cong F v)))
      ∙ sym (lUnit v)

    classify : isGroupoid B → Local b p → S.S¹ ≃ B
    classify bound local = F , R.force faithful local
      where
      module R = Recognition S.base S.loop (λ P → S.toPropElim {B = P})
                             isGroupoidS¹ bound F

module Target {B : Type₀} (b : B) (p : b ≡ b)
              (clocks : (n : ℕ) → Meter b p (Clock.State n) (Clock.step n)) where
  open Return b p
  module Read (n : ℕ) where
    open Clock n
    open Meter (clocks n)
    show : (k : ℕ) (h : k < size) →
      subst D (cong F (S.intLoop (pos k))) (put fzero) ≡ put (k , h)
    show zero h = substRefl {B = D} {x = b} (put fzero) ∙ cong put (toℕ-injective refl)
    show (suc k) h =
      substComposite (λ z → D (F z)) (S.intLoop (pos k)) S.loop (put fzero)
      ∙ cong (subst D p) (show k (suc-< h))
      ∙ advance (k , suc-< h) ∙ cong put (next k h)

    separates : cong F (S.intLoop (pos (suc n))) ≡ refl → ⊥
    separates e = znots (cong fst (faithful fzero (suc n , ≤-refl)
      (sym (substRefl {B = D} {x = b} (put fzero))
      ∙ cong (λ q → subst D q (put fzero)) (sym e) ∙ show (suc n) ≤-refl)))

  classify : isGroupoid B → Local b p → S.S¹ ≃ B
  classify = Infinite.classify Read.separates

-- A cumulative record of occurrences also suffices. A record is
-- carried by one reversible action on a larger state space. Ordinary
-- history extension by itself supplies no such action.
module Record {B : Type₀} (b : B) (p : b ≡ b) (m : Meter b p ℕ suc) where
  open Return b p
  open Meter m

  count : (k : ℕ) →
    subst D (cong F (S.intLoop (pos k))) (put zero) ≡ put k
  count zero = substRefl {B = D} {x = b} (put zero)
  count (suc k) =
    substComposite (λ z → D (F z)) (S.intLoop (pos k)) S.loop (put zero)
    ∙ cong (subst D p) (count k) ∙ advance k

  detects : Unbounded
  detects n e = znots (faithful zero (suc n)
    (sym (substRefl {B = D} {x = b} (put zero))
     ∙ cong (λ q → subst D q (put zero)) (sym e) ∙ count (suc n)))

  classify : isGroupoid B → Local b p → S.S¹ ≃ B
  classify = Infinite.classify detects

  -- The predecessor of the initial record lies outside the forward
  -- image. One cannot identify reversible transport with bare succession.
  before : D b
  before = subst D (sym p) (put zero)

  outside : (k : ℕ) → before ≡ put k → ⊥
  outside k e = znots (faithful zero (suc k)
    (sym (substSubst⁻ D p (put zero)) ∙ cong (subst D p) e ∙ advance k))
