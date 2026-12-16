{-# OPTIONS --safe --without-K #-}

module Wall1.BehaveSpineBoundary where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.GenericSubstitutionNaturality hiding (Fin; fzero; fsuc)
open import LawV2.SelfContainmentGenerativity using (_⊎_; inl; inr)
open import Wall1.ReflectBackend using (_×_)
open import Wall1.ProjectStep
open import Wall1.BehavePoint using (Must; Stable; single; point)
import Wall1.BehavePoint as P
import Wall1.ConsumerSyntax as K
import Wall1.ProjectSub as U

open import Wall1.BehaveSpine
open import Wall1.BehaveSpineCount using (code; computes; checked)
open import Wall1.ProjectOld using (embed)
import Wall1.BehaveBoundary as B

private variable
  I V W : Set
  s : Shape
  f g : KTm I
  t u v : KTm V

-- If we replace recoverability by a single successful run, the
-- generic path still specializes. The selected input then has a
-- successful name on every allowed call. No relational conclusion
-- about competing reducts follows from this specialization.
May : KTm V → Set
May {V} t = Σ V λ i → Steps t (k-var i)

Possible : Shape → KTm I → Set₁
Possible {I} s f = ∀ {V : Set} (σ : Sub I V) → (∀ i → Hit (σ i)) →
                    (xs : Args s V) → Ready s xs → May (call s (subst σ f) xs)

witness : (s : Shape) (f : KTm I) → Possible s f → May (sample s f)
witness s f h = h (raise {s = s}) (λ _ → _ , single) (fresh s inr) (prepared s inr)

enough : (s : Shape) (f : KTm I) → May (sample s f) → Possible s f
enough s f (i , e) σ h xs p with
  target s σ σ (λ j → fst (h j) , snd (h j) , snd (h j)) xs xs (diagonal s xs p) i
... | j , a , _ = j , append (transport s f e σ xs (reachable s xs p)) (a done)

-- There is a counterexample for every arity. Start from a perfectly
-- valid selector of an original slot. Supply the delayed expression
-- from BehaveBoundary at that slot under all of its lambdas.
module Example (s : Shape) (V : Set) where
  I₀ = Lift V
  original : KTm I₀
  original = code s k-unit-ty (inl bound)

  valid : Unary s original
  valid = checked s k-unit-ty (inl bound)

  put : Sub I₀ I₀
  put i = k-app (P.delay (k-var i)) B.weak

  bad : KTm I₀
  bad = subst put original

  -- In fact a path to the same slot exists even for completely
  -- arbitrary assignments and arguments, without stability.
  reaches : ∀ {W} (σ : Sub I₀ W) (xs : Args s W) →
            Steps (call s (subst σ bad) xs) (σ bound)
  reaches σ xs rewrite subst-comp σ put original =
    append (embed (computes s k-unit-ty (inl bound) (σ ∘s put) xs))
      (U.along σ B.call-may)

  possible : Possible s bad
  possible σ h xs _ = fst (h bound) , append (reaches σ xs) (snd (h bound) done)

  -- Under identity, every input list still permits a competing
  -- reduct that destroys the only possible answer.
  fails : (xs : Args s I₀) → Hit (call s bad xs) → K.Empty
  fails xs h with embed (computes s k-unit-ty (inl bound) put xs)
  ... | p = B.call-fails (P.later (force h (append p B.call-may) single) p)

  rejected : Unary s bad → K.Empty
  rejected h with h id-sub (λ _ → _ , single) (fresh s (λ _ → bound))
                    (prepared s (λ _ → bound))
  ... | e rewrite subst-id bad = fails _ e

  no-relation : Adm s bad → K.Empty
  no-relation h = rejected (unary {s = s} {f = bad} h)
