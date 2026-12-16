{-# OPTIONS --safe --without-K #-}

module Wall1.RepresentDependentAnswers where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Agda.Builtin.Nat using (Nat; suc; _+_)
open import LawV2.GenericSubstitutionNaturality hiding (Fin)
open import LawV2.SelfContainmentGenerativity using (Fin; fzero; fsuc; _≤_; fin-inj-le; Injective)
open import Wall1.FunIndexClosed using (Name; P; atom; A; label; send; prefix; available)
open import Wall1.FunIndexClosedCalls using (Binary; call; value; fill)
open import Wall1.ProjectStep using (Steps; done; more; Join; join; forward; back)
open import Wall1.ProjectSub using (along)
open import Wall1.RepresentSyntax using (Erase)
open import Wall1.RepresentSound using (agree; reflect; peak)
open import Wall1.RepresentDependent using (Covered; Der; der)
import Wall1.TransportJoin as J
import Wall1.FunIndexClosed as O
import Wall1.FunIndexClosedCalls as F
import Wall1.ProjectPaths as Path
import Wall1.RepresentSyntax as H
import Wall1.RepresentSub as U

private variable
  V I : Set

covered : Covered (prefix {I})
covered available = _ , (tt , tt) , available , J.same

private
  finish : ∀ {t : KTm (Name I)} {i} → Join t (label i) → Steps t (label i)
  finish (join _ p done) = p
  finish (join _ _ (more () _))

  finish-unit : ∀ {t : KTm V} → Join t k-unit → Steps t k-unit
  finish-unit (join _ p done) = p
  finish-unit (join _ _ (more () _))

  coincide : ∀ {t u : KTm (Name I)} {i j} → Path.Peak t → Path.Peak u →
             Steps t (label i) → Steps u (label j) → Join t u → i ≡ j
  coincide p q a b e = O.Answers.separate _ (reflect H.var H.var
    (Path.sufficient p (back (forward a)) (Path.sufficient q e (forward b))))

module Answers (I : Set) where
  Term = KTm (Name I)
  private variable
    t u : Term
  module Old = O.Answers I

  point : Der prefix t k-unit-ty → Steps t k-unit
  point (der p H.unit d) = finish-unit (agree p H.point (Old.point-only d))

  origin : Der prefix t A → I
  origin (der _ (H.app H.var H.point) d) = Old.origin d

  result : (h : Der prefix t A) → Steps t (label (origin h))
  result (der p (H.app H.var H.point) d) = finish (agree p H.var (Old.result d))

  -- After specialization the target itself can diverge or contain
  -- uncertified operations. This is still an oriented reduction.
  later : (h : Der prefix t A) (σ : Sub (Name I) V) → Steps (subst σ t) (σ (atom (origin h)))
  later h σ = along σ (result h)

  necessary : (h : Der prefix t A) (k : Der prefix u A) → Join t u → origin h ≡ origin k
  necessary h@(der p _ _) k@(der q _ _) = coincide (peak p) (peak q) (result h) (result k)

  sufficient : (h : Der prefix t A) (k : Der prefix u A) → origin h ≡ origin k → Join t u
  sufficient h k e = join _ (result h) (cast e (result k))
    where
    cast : ∀ {i j} {u : Term} → i ≡ j → Steps u (label j) → Steps u (label i)
    cast refl s = s

  decode : ∀ i → Der prefix (label i) A
  decode i = der H.var (H.app H.var H.point) (Old.decode i)

  onto : ∀ i → origin (decode i) ≡ i
  onto = Old.onto

  module Record {X : Set} (save : ∀ {t : Term} → Der prefix t A → X) where
    Reflects = ∀ {t u : Term} (h : Der prefix t A) (k : Der prefix u A) →
               save h ≡ save k → Join t u

    canonical : I → X
    canonical i = save (decode i)

    injective : Reflects → Injective canonical
    injective ok {x} {y} e = trans (sym (onto x)) (trans
      (necessary (decode x) (decode y) (ok (decode x) (decode y) e)) (onto y))

module Count (n k : Nat)
  (save : ∀ {t : KTm (Name (Fin (n + 2)))} → Der prefix t A → Fin k) where
  open Answers.Record (Fin (n + 2)) save
  minimum : Reflects → n + 2 ≤ k
  minimum ok = fin-inj-le canonical (injective ok)

-- A certified binary implementation can contain nested projections in
-- its body, annotations or motives. One call still detects its entire
-- behaviour under arbitrary later substitutions and arbitrary arguments.
module Selectors (I : Set) where
  module Old = F.Tests I
  open Old using (sample; code)
  Term = KTm (Name I)
  Choice = Lift (Lift I)
  private variable
    f g : Term

  private
    raise : I → Choice
    raise i = free (free i)

    lifting : U.Maps (send raise) (send raise)
    lifting P = H.var
    lifting (atom i) = H.var

    sampled : Erase f g → Erase (sample f) (sample g)
    sampled p = H.app (H.app (U.plug lifting p) H.var) H.var

    regular : Der prefix f Binary → Path.Peak (sample f)
    regular (der p _ _) = peak (sampled p)

  choice : Der prefix f Binary → Choice
  choice (der _ (H.pi (H.app H.var H.point)
                    (H.pi (H.app H.var H.point) (H.app H.var H.point))) d) =
    F.Selector.choice d

  result : (h : Der prefix f Binary) → Steps (sample f) (label (choice h))
  result (der p (H.pi (H.app H.var H.point)
                    (H.pi (H.app H.var H.point) (H.app H.var H.point))) d) =
    finish (agree (sampled p) H.var (Old.reads d))

  private
    fuse : (σ : Sub (Name I) V) (x y : KTm V) (f : Term) →
           subst (fill (fill σ x) y) (subst (send raise) f) ≡ subst σ f
    fuse σ x y f = trans (subst-comp (fill (fill σ x) y) (send raise) f)
      (subst-cong (λ { P → refl ; (atom _) → refl }) f)

  later : (h : Der prefix f Binary) (σ : Sub (Name I) V) (x y : KTm V) →
          Steps (call (subst σ f) x y) (value σ x y (choice h))
  later {f = f} h σ x y = cast (fuse σ x y f) (along (fill (fill σ x) y) (result h))
    where
    cast : ∀ {a b} → a ≡ b → Steps (call a x y) (value σ x y (choice h)) →
           Steps (call b x y) (value σ x y (choice h))
    cast refl p = p

  Equal : Term → Term → Set₁
  Equal f g = ∀ {V : Set} (σ : Sub (Name I) V) (x y : KTm V) →
              Join (call (subst σ f) x y) (call (subst σ g) x y)

  distinguish : (h : Der prefix f Binary) (k : Der prefix g Binary) →
                Join (sample f) (sample g) → choice h ≡ choice k
  distinguish h k = coincide (regular h) (regular k) (result h) (result k)

  necessary : (h : Der prefix f Binary) (k : Der prefix g Binary) →
              Equal f g → choice h ≡ choice k
  necessary h k e = distinguish h k (e (send raise) _ _)

  sufficient : (h : Der prefix f Binary) (k : Der prefix g Binary) →
               choice h ≡ choice k → Equal f g
  sufficient h k e σ x y = join _ (later h σ x y)
    (cast (cong (value σ x y) e) (later k σ x y))
    where
    cast : ∀ {a b t : KTm _} → a ≡ b → Steps t b → Steps t a
    cast refl p = p

  generic : (h : Der prefix f Binary) (k : Der prefix g Binary) →
            Join (sample f) (sample g) → Equal f g
  generic h k q = sufficient h k (distinguish h k q)

  private
    pick : ∀ i → Erase (Old.pick i) (Old.pick i)
    pick bound = H.var
    pick (free bound) = H.var
    pick (free (free i)) = H.var

  checks : ∀ i → Der prefix (code i) Binary
  checks i = der (H.lam (H.app H.var H.point) (H.lam (H.app H.var H.point) (pick i)))
    (H.pi (H.app H.var H.point) (H.pi (H.app H.var H.point) (H.app H.var H.point))) (Old.checks i)

  onto : ∀ i → choice (checks i) ≡ i
  onto = Old.onto

  factor : (h : Der prefix f Binary) → Equal f (code (choice h))
  factor h = sufficient h (checks (choice h)) (sym (onto (choice h)))

-- A proof-sensitive static recorder still needs n+4 distinct codes
-- if equality of records promises agreement on all calls. Choice
-- itself realizes the bound.
module SelectorCount (n : Nat) where
  open Selectors (Fin (n + 2))

  private
    right : ∀ m k → (m + suc k) ≡ suc (m + k)
    right Agda.Builtin.Nat.zero _ = refl
    right (suc m) k = cong suc (right m k)

    size : (n + 4) ≡ suc (suc (n + 2))
    size = trans (right n 3) (cong suc (right n 2))

    from : ∀ {m} → Fin (suc (suc m)) → Lift (Lift (Fin m))
    from fzero = bound
    from (fsuc fzero) = free bound
    from (fsuc (fsuc i)) = free (free i)

    to : ∀ {m} → Lift (Lift (Fin m)) → Fin (suc (suc m))
    to bound = fzero
    to (free bound) = fsuc fzero
    to (free (free i)) = fsuc (fsuc i)

    decode-encode : ∀ {m} (i : Lift (Lift (Fin m))) → from (to i) ≡ i
    decode-encode bound = refl
    decode-encode (free bound) = refl
    decode-encode (free (free i)) = refl

    encode-decode : ∀ {m} (i : Fin (suc (suc m))) → to (from i) ≡ i
    encode-decode fzero = refl
    encode-decode (fsuc fzero) = refl
    encode-decode (fsuc (fsuc i)) = refl

  Records : Nat → Set₁
  Records k = ∀ {f : Term} → Der prefix f Binary → Fin k

  Reflects : ∀ {k} → Records k → Set₁
  Reflects h = ∀ {f g : Term} (p : Der prefix f Binary) (q : Der prefix g Binary) →
               h p ≡ h q → Equal f g

  minimum : ∀ {k} (h : Records k) → Reflects h → n + 4 ≤ k
  minimum {k} h e rewrite size = fin-inj-le canonical injective
    where
    canonical : Fin (suc (suc (n + 2))) → Fin k
    canonical i = h (checks (from i))
    injective : Injective canonical
    injective {i} {j} w = trans (sym (encode-decode i)) (trans
      (cong to (trans (sym (onto (from i))) (trans
        (necessary (checks (from i)) (checks (from j)) (e (checks (from i)) (checks (from j)) w))
        (onto (from j))))) (encode-decode j))

  attained : Σ (Records (n + 4)) Reflects
  attained rewrite size = (λ p → to (choice p)) ,
    (λ p q e → sufficient p q
      (trans (sym (decode-encode (choice p))) (trans (cong from e) (decode-encode (choice q)))))
