{-# OPTIONS --safe --without-K #-}

module Wall1.BehavePanel where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.GenericSubstitutionNaturality hiding (Fin; fzero; fsuc)
open import LawV2.SelfContainmentGenerativity using
  (_⊎_; inl; inr; Fin; fzero; fsuc; _≤_; z≤n; s≤s; ≤-refl)
open import Wall1.ReflectBackend using (_×_)
open import Wall1.ProjectStep
import Wall1.ConsumerSyntax as K
import Wall1.ProjectSub as U
import Wall1.TransportJoin as J
open J using (_≈_)
import Wall1.TransportCongruence as G
import Wall1.FunIndexBackendClients as H
import Wall1.BehavePoint as D
import Wall1.BehaveSafety as S
import Wall1.BehaveAlias as A
open import Wall1.BehaveSpine hiding (necessary; sufficient)
import Wall1.ProjectPaths as P
open import Wall1.BehaveSpineCount using (arity; enumerate)

private variable
  I V W : Set
  k m n : Nat

-- The target may be infinite. Decidable equality permits a finite
-- list of its used names with a left inverse on that list.
Discrete : Set → Set
Discrete W = (x y : W) → (x ≡ y) ⊎ (x ≡ y → K.Empty)

private
  finite : Discrete (Fin n)
  finite fzero fzero = inl refl
  finite fzero (fsuc _) = inr (λ ())
  finite (fsuc _) fzero = inr (λ ())
  finite (fsuc i) (fsuc j) with finite i j
  ... | inl p = inl (cong fsuc p)
  ... | inr n = inr (λ { refl → n refl })

  room : k ≤ n → k ≤ suc n
  room z≤n = z≤n
  room (s≤s h) = s≤s (room h)

  cons : W → (Fin k → W) → Fin (suc k) → W
  cons x r fzero = x
  cons x r (fsuc i) = r i

  find : Discrete W → (x : W) (r : Fin k → W) →
         (Σ _ λ i → x ≡ r i) ⊎ (∀ i → x ≡ r i → K.Empty)
  find {k = zero} d x r = inr (λ ())
  find {k = suc k} d x r with d x (r fzero)
  ... | inl p = inl (fzero , p)
  ... | inr p with find d x (r ∘ fsuc)
  ...   | inl (i , e) = inl (fsuc i , e)
  ...   | inr q = inr (λ { fzero → p ; (fsuc i) → q i })

  prepend : (d : Discrete W) (x : W) (r : Fin k → W) →
            (∀ i → x ≡ r i → K.Empty) → U.Split r → U.Split (cons x r)
  prepend {W = W} {k = k} d x r n (U.inverse down law) = U.inverse retract proof
    where
    retract : Sub W (Fin (suc k))
    retract y with d x y
    ... | inl _ = k-var fzero
    ... | inr _ = rename fsuc (down y)

    absurd : ∀ {X : Set} → K.Empty → X
    absurd ()

    proof : ∀ i → retract (cons x r i) ≡ k-var i
    proof fzero with d x x
    ... | inl _ = refl
    ... | inr p = absurd (p refl)
    proof (fsuc i) with d x (r i)
    ... | inl e = absurd (n i e)
    ... | inr _ = cong (rename fsuc) (law i)

  Cover : Nat → (I → W) → Set
  Cover {I} {W} m r = Σ Nat λ k → (k ≤ m) ×
    Σ (I → Fin k) λ c → Σ (Fin k → W) λ e → U.Split e × (e ∘ c ≗ r)

  image : Discrete W → (r : Fin m → W) → Cover m r
  image {m = zero} d r = 0 , z≤n , (λ ()) , r , U.inverse (λ _ → k-unit) (λ ()) , (λ ())
  image {m = suc m} d r with image d (r ∘ fsuc)
  ... | k , h , c , e , p , g with find d (r fzero) e
  ...   | inl (i , l) = k , room h , cons i c , e , p , (λ { fzero → sym l ; (fsuc j) → g j })
  ...   | inr a = suc k , s≤s h , cons fzero (fsuc ∘ c) , cons (r fzero) e ,
                  prepend d (r fzero) e a p , (λ { fzero → refl ; (fsuc j) → g j })

cover : (s : Shape) → Discrete W → (r : Choice s (Fin n) → W) → Cover (arity s + n) r
cover {n = n} s d r with enumerate {n} s
... | idx , label , sec with image d (r ∘ label)
... | k , h , c , e , p , g = k , h , (c ∘ idx) , e , p , λ i → trans (g (idx i)) (cong r (sec i))

-- The actual inputs may contain readers. Only their conversions
-- to the displayed ground data must be by the old rules.
Inputs : (s : Shape) → Args s W → (Pos s → W) → Set
Inputs nil _ _ = ⊤
Inputs (unit s) (x , xs) r = (x ≈ k-unit) × Inputs s xs r
Inputs (arg s) (x , xs) r = (x ≈ k-var (r bound)) × Inputs s xs (r ∘ free)

private
  literal : (s : Shape) (r : Pos s → W) → Inputs s (fresh s r) r
  literal nil _ = tt
  literal (unit s) r = J.same , literal s r
  literal (arg s) r = J.same , literal s (r ∘ free)

  specialize : (s : Shape) (xs : Args s W) (v : Pos s → I) (r : I → W)
               (t : KTm I) (u : KTm W) → u ≈ subst (k-var ∘ r) t →
               Inputs s xs (r ∘ v) →
               call s u xs ≈ subst (k-var ∘ r) (call s t (fresh s v))
  specialize nil _ _ _ _ _ p _ = p
  specialize (unit s) (x , xs) v r t u p (e , q) =
    specialize s xs v r (k-app t k-unit) (k-app u x) (G.apps p e) q
  specialize (arg s) (x , xs) v r t u p (e , q) =
    specialize s xs (v ∘ free) r (k-app t (k-var (v bound))) (k-app u x) (G.apps p e) q

  actual : (s : Shape) (f : KTm I) (r : Choice s I → W) (σ : Sub I W) (xs : Args s W) →
           (∀ i → σ i ≈ k-var (r (inl i))) → Inputs s xs (r ∘ inr) →
           call s (subst σ f) xs ≈ subst (k-var ∘ r) (sample s f)
  actual s f r σ xs h = specialize s xs inr r (subst (raise {s = s}) f) (subst σ f)
    (J.via (H.sub {g = k-var ∘ r ∘ inl} h f)
            (G.by-eq (sym (subst-comp (k-var ∘ r) (raise {s = s}) f))))

  change : ∀ {t u : KTm W} → t ≈ u → Hit u → Hit t
  change e (i , p) = i , D.normal (λ ()) e p

-- Recover a path in the original context using the slot enumeration.
private
  pull-name : (t : KTm I) (c : I → W) (l : W → I) → (∀ i → l (c i) ≡ i) →
              Hit (subst (k-var ∘ c) t) → Hit t
  pull-name t c l sec (j , h) = l j , proof
    where
    proof : D.Must t (k-var (l j))
    proof {u} p with U.along (k-var ∘ l) (h (U.along (k-var ∘ c) p))
    ... | q rewrite subst-comp (k-var ∘ l) (k-var ∘ c) u
                  | subst-cong {σ₁ = (k-var ∘ l) ∘s (k-var ∘ c)} {σ₂ = id-sub}
                               (λ i → cong k-var (sec i)) u
                  | subst-id u = q

-- Finitely many tests on a possibly infinite reduction relation.
module Check {n : Nat} (s : Shape) (f : KTm (Fin n)) where
  Panel : Set
  Panel = ∀ {k} → k ≤ arity s + n → (c : Choice s (Fin n) → Fin k) →
          Hit (subst (k-var ∘ c) (sample s f))

  All : Set₁
  All = ∀ {W : Set} → Discrete W → (r : Choice s (Fin n) → W) →
        (σ : Sub (Fin n) W) (xs : Args s W) → (∀ i → σ i ≈ k-var (r (inl i))) →
        Inputs s xs (r ∘ inr) → Hit (call s (subst σ f) xs)

  necessary : All → Panel
  necessary h p c = change (J.back (actual s f c (k-var ∘ c ∘ inl) (fresh s (c ∘ inr))
    (λ _ → J.same) (literal s (c ∘ inr))))
    (h finite c (k-var ∘ c ∘ inl) (fresh s (c ∘ inr)) (λ _ → J.same) (literal s (c ∘ inr)))

  extend : Panel → Discrete W → (r : Choice s (Fin n) → W) →
           Hit (subst (k-var ∘ r) (sample s f))
  extend h d r with cover s d r
  ... | k , p , c , e , sec , eq =
    change (G.by-eq (sym (trans (subst-comp (k-var ∘ e) (k-var ∘ c) (sample s f))
                      (subst-cong (λ i → cong k-var (eq i)) (sample s f)))))
      (A.sufficient {σ = k-var ∘ e} (S.split sec 0) (λ i → e i , D.single) (h p c))

  sufficient : Panel → All
  sufficient h d r σ xs a b = change (actual s f r σ xs a b) (extend h d r)

  original : Panel → Hit (sample s f)
  original h with enumerate {n} s
  ... | idx , label , sec = pull-name (sample s f) idx label sec (h ≤-refl idx)

  select : Panel → Choice s (Fin n)
  select h = fst (original h)

  identifies : (h : Panel) → Discrete W → (r : Choice s (Fin n) → W) →
               (σ : Sub (Fin n) W) (xs : Args s W) → (∀ i → σ i ≈ k-var (r (inl i))) →
               Inputs s xs (r ∘ inr) → D.Must (call s (subst σ f) xs) (k-var (r (select h)))
  identifies h d r σ xs a b =
    D.normal (λ ()) (actual s f r σ xs a b)
      (force (extend h d r) (U.along (k-var ∘ r) (snd (original h) done)) D.single)

  -- One path plus finitely many confluence obligations suffice.
  Cones : Set
  Cones = ∀ {k} → k ≤ arity s + n → (c : Choice s (Fin n) → Fin k) →
          P.Peak (subst (k-var ∘ c) (sample s f))

  peaks : Panel → Cones
  peaks h p c = D.peak (snd (h p c))

  admit : {i : Choice s (Fin n)} → Steps (sample s f) (k-var i) → Cones → Panel
  admit {i} p h q c = c i , D.recover (λ ()) (h q c) (U.along (k-var ∘ c) p)

  -- The full domain implies the panel, without any restriction
  -- on source code and without deciding reduction.
  restrict : Unary s f → Panel
  restrict h p c = change (J.back (actual s f c (k-var ∘ c ∘ inl) (fresh s (c ∘ inr))
    (λ _ → J.same) (literal s (c ∘ inr))))
    (h (k-var ∘ c ∘ inl) (λ _ → _ , D.single) (fresh s (c ∘ inr)) (prepared s (c ∘ inr)))
