{-# OPTIONS --safe --without-K #-}

module Wall1.BehaveApart where

open import Agda.Builtin.Nat using (zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import LawV2.GenericSubstitutionNaturality
import Wall1.ConsumerSyntax as K
open K using (Empty)
open import Wall1.CompositionSyntax using (up)
open import Wall1.ProjectStep
open import Wall1.ProjectPaths using (Peak; original)
import Wall1.ProjectOld as O
import Wall1.ProjectSub as U
open import LawV2.SelfContainmentGenerativity using (_⊎_; inl; inr)
import Wall1.BehavePoint as F
import Wall1.BehaveBoundary as B
import Wall1.BehaveFreeze as Z
import Wall1.BehaveSafety as S
open S using (PeakMap; StableMap)

private variable
  V W : Set
  a b t u : KTm V
  σ : Sub V W

-- Guard a normal lambda with an eliminator, then apply the result
-- to the point. If the guard can reach the point, beta supplies the
-- separate marker inside the frozen closed Klop example.
hidden : KTm V
hidden = k-lam k-unit-ty (Z.pack B.raw)

guard : KTm V → KTm V
guard t = k-app (K.use (k-lam k-unit-ty k-unit-ty) hidden t) k-unit

release : Steps t k-unit → Steps (guard t) B.raw
release p = append (inside (λ e → ap₁ (ap₂ e)) p)
  (more (ap₁ compute) (more beta (O.embed (Z.unpack B.raw))))

Miss : KTm V → Set
Miss t = Steps t k-unit → Empty

private
  -- As long as the guard misses, only its marker can move.
  track : Miss t → Steps (guard t) u → Σ _ λ x → Σ (Steps t x) λ _ → guard x ≡ u
  track h done = _ , done , refl
  track h (more (ap₁ compute) _) with h done
  ... | ()
  track h (more (ap₂ ()) _)
  track h (more (ap₁ (ap₁ (ap₁ (ap₁ ())))) _)
  track h (more (ap₁ (ap₁ (ap₁ (ap₂ (lam₁ ()))))) _)
  track h (more (ap₁ (ap₁ (ap₁ (ap₂ (lam₂ ()))))) _)
  track h (more (ap₁ (ap₁ (ap₂ (lam₁ ())))) _)
  track h (more (ap₁ (ap₁ (ap₂ (lam₂ p)))) _) with Z.frozen bound (up B.raw) p
  ... | ()
  track h (more (ap₁ (ap₂ p)) ps) with track (λ q → h (more p q)) ps
  ... | _ , q , e = _ , more p q , e

held : Peak t → Miss t → Peak (guard t)
held h n p q with track n p | track n q
... | _ , l , refl | _ , r , refl = respect (λ e → ap₁ (ap₂ e)) (h l r)

blocked : Peak (guard t) → Miss t
blocked h p = B.fork (λ l r → h (append (release p) l) (append (release p) r))

-- The wrapper is closed except for the marker. A new reduction to
-- the point would turn a confluent source into a nonconfluent one.
preserve-miss : PeakMap σ → Peak t → Miss t → Miss (subst σ t)
preserve-miss h k n = blocked (h (held k n))

Apart : KTm V → KTm V → Set
Apart a b = Join a b → Empty

-- Preservation of disjointness needs no decidability hypothesis.
-- Extracting a join from double negation would require more.
apart : PeakMap σ → Peak a → Peak b → Apart a b → Apart (subst σ a) (subst σ b)
apart h k l n j = preserve-miss h (S.separate k l n) (S.reject n) (S.reach j)

old : StableMap σ → O.Old a → O.Old b → Apart a b → Apart (subst σ a) (subst σ b)
old h k l = apart (S.necessary h) (original k) (original l)

-- In particular, even a renaming that identifies two distinct
-- names fails to preserve all stable raw point results.
private
  variable-join : ∀ {i j : V} → Join (k-var i) (k-var j) → i ≡ j
  variable-join (join _ done done) = refl
  variable-join (join _ (more () _) _)
  variable-join (join _ done (more () _))

distinct : ∀ {σ : Sub V W} → StableMap σ → ∀ {i j} →
           (i ≡ j → Empty) → Apart (σ i) (σ j)
distinct h n = apart (S.necessary h) (F.peak F.single) (F.peak F.single)
  (λ j → n (variable-join j))

contract : ∀ {r : V → W} {i j : V} → (i ≡ j → Empty) → r i ≡ r j →
           StableMap (k-var ∘ r) → Empty
contract {W = W} n e h = distinct h n (meet e)
  where
  meet : ∀ {x y : W} → x ≡ y → Join (k-var x) (k-var y)
  meet refl = same

private
  abort : ∀ {A : Set} → Empty → A
  abort ()

reflect : PeakMap σ → Peak a → Peak b → (Join a b ⊎ Apart a b) →
          Join (subst σ a) (subst σ b) → Join a b
reflect h k l (inl j) _ = j
reflect h k l (inr n) p = abort (apart h k l n p)

-- For finite contexts the criterion on renamings is exact. Search
-- the source for a preimage. An unused target can map back to the
-- point, including when the source is empty.
Injective : (V → W) → Set
Injective r = ∀ {i j} → r i ≡ r j → i ≡ j

private
  cancel : ∀ {n} {i j : Fin n} → fsuc i ≡ fsuc j → i ≡ j
  cancel refl = refl

  compare : ∀ {n} (i j : Fin n) → (i ≡ j) ⊎ (i ≡ j → Empty)
  compare fzero fzero = inl refl
  compare fzero (fsuc _) = inr (λ ())
  compare (fsuc _) fzero = inr (λ ())
  compare (fsuc i) (fsuc j) with compare i j
  ... | inl p = inl (cong fsuc p)
  ... | inr n = inr (λ p → n (cancel p))

  search : ∀ {m n} → (Fin m → Fin n) → Sub (Fin n) (Fin m)
  search {zero} _ _ = k-unit
  search {suc m} r y with compare y (r fzero)
  ... | inl _ = k-var fzero
  ... | inr _ = rename fsuc (search (r ∘ fsuc) y)

  inverse : ∀ {m n} (r : Fin m → Fin n) → Injective r →
            ∀ i → search r (r i) ≡ k-var i
  inverse r h fzero with compare (r fzero) (r fzero)
  ... | inl _ = refl
  ... | inr n = abort (n refl)
  inverse r h (fsuc i) with compare (r (fsuc i)) (r fzero)
  ... | inl e = cong k-var (sym (h e))
  ... | inr _ = cong (rename fsuc) (inverse (r ∘ fsuc) (λ e → cancel (h e)) i)

finite-safe : ∀ {m n} (r : Fin m → Fin n) → Injective r → S.Safe (k-var ∘ r)
finite-safe r h = S.split (U.inverse (search r) (inverse r h))

finite-only : ∀ {m} {r : Fin m → W} → StableMap (k-var ∘ r) → Injective r
finite-only {r = r} h {i} {j} e with compare i j
... | inl p = p
... | inr n = abort (contract {r = r} n e h)
