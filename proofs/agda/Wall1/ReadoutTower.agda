{-# OPTIONS --safe --without-K #-}

module Wall1.ReadoutTower where

open import Wall1.ReturnSyntax
open import Wall1.ReadoutTrace hiding (_,_; use-at)
open import Agda.Builtin.Sigma using (_,_)
open import Wall1.ReadoutLiteral
open import Wall1.ReadoutCompile using (emit; selector; shape; amount; readout)
open import Wall1.ReadoutIndependence using (send)
open import Wall1.ReturnBoundary using (P)
open import Wall1.ReadoutReceiptExample using (use-at)
open import LawV2.GenericSubstitutionNaturality using
  (KTm; k-unit; k-unit-ty; k-lam; k-app; k-var)
import Wall1.CompositionSyntax as C
import Wall1.ConsumerSyntax as K
import Wall1.CoverPrefix as N
import Wall1.ReflectFixed as F
import Wall1.ReflectBackend as B
import Wall1.ReflectReduction as D
import Wall1.SpecializeDiamond as S
open S using (via; stop; step; forward; stay)
open D using (Strict)

-- Every step uses just a registered computation under the fixed
-- predicate P. The evidence term does not change. Arbitrarily many
-- stock-distinct term and type pairs land in the same answer class.
r : Nat → Expr
r zero = point
r (suc n) = elim unit-type (r n) point

term : Nat → Expr
term n = elim (P (local 0)) (local 0) (r n)

index-ok : ∀ n → Der basic Γ (inputs 2) (r n) unit-type
index-ok zero = intro
index-ok (suc n) = use unit (index-ok n) intro

before : ∀ n → Der basic Γ (inputs 2) (term n) (P (r n))
before n = use (call (old (old last)) (more (var here) done)) (var here) (index-ok n)

consume : ∀ n {e} → Der basic Γ (inputs 2) e (P (r n)) → Der basic Γ (inputs 2) e A
consume zero d = d
consume (suc n) d = consume n (send {a = unit-type} {b = r n} (P (local 0)) d)

after : ∀ n → Der basic Γ (inputs 2) (term n) A
after n = consume n (before n)

same-answer : ∀ n → term n ≈ local 0
same-answer n = _×_.proj₂ (selects (after n))

one : ∀ n → N.count N.weight (emit (term n)) ≡ 1
one n = amount (selector (after n))

-- Stock typing independently sees the original dependent index.
constant = k-lam {N.Name} k-unit-ty k-unit-ty
motive = k-lam {N.Name} k-unit-ty (k-app (C.up (k-var N.P)) C.here)
family-at : KTm N.Name → KTm N.Name
family-at t = k-app (k-var N.P) t

index-stock : ∀ n → Strict N.prefix (emit (r n)) k-unit-ty
index-stock zero = D.point S.same
index-stock (suc n) = D.change
  (use-at (D.lam (D.owner S.same) (D.owner S.same) S.same)
    (D.change (index-stock n) (S.back β)) (D.point S.same)) β
  where
  β : k-app constant k-unit S.≈ k-unit-ty
  β = forward (step (S.beta S.unitTy S.star) stop)

β : ∀ t → k-app motive t S.≈ family-at t
β t = forward (step (S.beta (stay _) (stay t)) stop)

stock : ∀ n → Strict N.prefix (emit (term n)) (family-at (emit (r n)))
stock n = D.change (use-at family-ok (D.change (D.var S.same S.same) (S.back (β k-unit)))
  (index-stock n)) (β _)
  where
  family-ok : Strict N.prefix motive B.family
  family-ok = D.lam (D.owner S.same)
    (D.app (D.wk (D.var S.same S.same)) (D.var S.same S.same) S.same) S.same

private
  peel : ∀ {a b : KTm N.Name} → K.use constant a k-unit ≡ K.use constant b k-unit → a ≡ b
  peel refl = refl

  separate : ∀ m n → emit (r m) ≡ emit (r n) → m ≡ n
  separate zero zero e = refl
  separate zero (suc n) ()
  separate (suc m) zero ()
  separate (suc m) (suc n) e = cong suc (separate m n (peel e))

  drop : ∀ {a b g : KTm N.Name} f → k-app f a ≡ k-app g b → a ≡ b
  drop f refl = refl

  normals : ∀ n → S.Normal (family-at (emit (r n)))
  normals n = F.normal (F.feed (F.name N.P) (shape (readout (index-ok n))))

distinct : ∀ m n → emit (term m) S.≈ emit (term n) → m ≡ n
distinct m n e = separate m n (drop _ (S.unique
  (F.normal (shape (selector (after m)))) (F.normal (shape (selector (after n)))) e))

distinct-types : ∀ m n → family-at (emit (r m)) S.≈ family-at (emit (r n)) → m ≡ n
distinct-types m n e = separate m n (drop _ (S.unique (normals m) (normals n) e))

-- For each positive n the target P(*) is *genuinely* new, despite
-- the exact same payload support before and after conversion.
required : ∀ m n → Strict N.prefix (emit (term m)) (family-at (emit (r n))) → m ≡ n
required m n h with B.use-inv (D.embed h)
... | _ , _ , _ , eq = distinct-types m n eq

needs-authority : ∀ n → Strict N.prefix (emit (term (suc n))) N.A → ⊥
needs-authority n h with required (suc n) 0 h
... | ()
