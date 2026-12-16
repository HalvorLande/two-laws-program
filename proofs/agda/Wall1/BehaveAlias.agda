{-# OPTIONS --safe --without-K #-}

module Wall1.BehaveAlias where

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.GenericSubstitutionNaturality
import Wall1.ConsumerSyntax as K
open import Wall1.ProjectStep
import Wall1.ProjectOld as O
open O using (Old)
import Wall1.ProjectPaths as P
import Wall1.RepresentStrip as L
import Wall1.ProjectSub as U
open import Wall1.CompositionSyntax using (here; up; cut; one; under; drop)
import Wall1.TransportJoin as J
open J using (_≈_)
import Wall1.TransportCongruence as G
open import Wall1.ReflectBackend using (_×_)
open import Wall1.BehavePoint using (Stable; Must; delay; constant)

private variable
  V W Z : Set
  a b c d f g i j r s t u v w x y z A B : KTm V

import Wall1.BehavePoint as D
import Wall1.BehaveFrame as H
import Wall1.BehaveSafety as S
import Wall1.BehaveApart as T
open import Wall1.BehaveSpine using (Hit; Shape; Unary; sample; call; Args; Ready)
import Wall1.BehaveSpine as Sp
import Wall1.BehaveSpineCount as Cn
open import LawV2.SelfContainmentGenerativity using (inl; inr)

-- An old eliminator cannot bypass its index even if the slot
-- supplied as its branch happens to be a packet.
private
  force : ∀ {i : V} → Steps (K.use k-unit-ty t r) (k-var i) → Steps r k-unit
  force (more compute _) = done
  force (more (ap₁ (ap₁ (ap₁ ()))) _)
  force (more (ap₁ (ap₁ (ap₂ ()))) _)
  force (more (ap₁ (ap₂ _)) q) = force q
  force (more (ap₂ p) q) = more p (force q)

required : Hit (K.use k-unit-ty t r) → Stable r
required (_ , h) p = force (h (inside ap₂ p))

Preserves : Sub V W → Set
Preserves {V} σ = ∀ {t : KTm V} → Hit t → Hit (subst σ t)

entries : {σ : Sub V W} → Preserves σ → ∀ i → Hit (σ i)
entries h i = h (i , D.single)

necessary : {σ : Sub V W} → V → Preserves σ → S.StableMap σ
necessary {σ = σ} i h {t} p =
  required (h {K.use k-unit-ty (k-var i) t} (i , H.must (H.elim p) D.single))

sufficient : {σ : Sub V W} → S.StableMap σ → (∀ i → Hit (σ i)) → Preserves σ
sufficient {σ = σ} m h (i , p) with h i
... | j , q = j , D.recover (λ ()) (S.necessary m (D.peak p)) (append (U.along σ (p done)) (q done))

-- For each argument list shape a single client detects whether
-- two ready source slots are disjoint. All results concern the
-- fully applied raw term, including reductions under lambdas.
mark : KTm V → KTm V → KTm V
mark t u = S.test q q
  where q = T.guard (S.test t u)

positive : P.Peak t → P.Peak u → T.Apart t u → Stable (mark t u)
positive h k n = S.accept (T.held (S.separate h k n) (S.reject n))

negative : Stable (mark t u) → T.Apart t u
negative p j = T.blocked (S.detect p) (S.reach j)

var-join : ∀ {i j : V} → Join (k-var i) (k-var j) → i ≡ j
var-join (join _ done done) = refl
var-join (join _ (more () _) _)
var-join (join _ done (more () _))

module Example (s : Shape) (V : Set) (i j : V) (different : i ≡ j → K.Empty) where
  original = Cn.code s k-unit-ty (inl i)

  put : Sub V V
  put l = K.use k-unit-ty (k-var l) (mark (k-var i) (k-var j))

  client = subst put original

  run : (σ : Sub V W) (xs : Args s W) → call s (subst σ client) xs ≈ subst σ (put i)
  run σ xs rewrite subst-comp σ put original =
    J.forward (Cn.computes s k-unit-ty (inl i) (σ ∘s put) xs)

  yes : (σ : Sub V W) (xs : Args s W) → (h : ∀ l → Hit (σ l)) →
        T.Apart (σ i) (σ j) → Must (call s (subst σ client) xs) (k-var (fst (h i)))
  yes σ xs h n = D.normal (λ ()) (run σ xs)
    (H.must (H.elim (positive (D.peak (snd (h i))) (D.peak (snd (h j))) n)) (snd (h i)))

  only : (σ : Sub V W) (xs : Args s W) →
         Hit (call s (subst σ client) xs) → T.Apart (σ i) (σ j)
  only σ xs (l , p) = negative (required (l , D.normal (λ ()) (J.back (run σ xs)) p))

  -- Even recoverability from EVERY reduct at the generic test
  -- does not decide admission.
  generic : Must (sample s client) (k-var (inl i))
  generic = yes (Sp.raise {s = s}) (Sp.fresh s inr) (λ _ → _ , D.single)
    (λ p → different (inj (var-join p)))
    where
    inj : _≡_ {A = Sp.Choice s V} (inl i) (inl j) → i ≡ j
    inj refl = refl

  fails : Unary s client → K.Empty
  fails p = only (λ _ → k-var i) (Sp.fresh s (λ _ → i))
    (p (λ _ → k-var i) (λ _ → i , D.single) (Sp.fresh s (λ _ → i))
       (Sp.prepared s (λ _ → i))) same
