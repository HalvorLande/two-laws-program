{-# OPTIONS --safe --without-K #-}

module Wall1.FunIndexOpacity where

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import LawV2.GenericSubstitutionNaturality
open import Wall1.ReflectFixed using (extend)
open import Wall1.CompositionSyntax using (here; up)
import Wall1.ConsumerSyntax as K
open K using (Step; Steps; use; Empty; Theory; stock; plus-compute)

import Wall1.FunIndexRelation as R
import Wall1.FunIndexSimulation as Sim
open import Wall1.FunIndexGuard
open import Wall1.FunIndexBackend using (C)
open import Wall1.FunIndexRelation using (Rel; A)
open import Wall1.FunIndexReflection using (begin)
open import Wall1.CoverErase using (apply; compute)
open import Wall1.CompositionSyntax using (cut; drop; one; cut-rename)
import Wall1.CoverConversion as B
import Wall1.TransportJoin as J
import Wall1.TransportCongruence as G
import Wall1.SpecializeDiamond as S
import Wall1.ForkLift as F

private variable
  V W : Set
  a b t u : KTm V
  α δ : V → Nat
  n : Nat
  i : Theory

private variable
  Z : Set
  j : Z → V
  s : Z

-- A client that reduces a stuck packet to a specific name must
-- yield that very name with ANY expression in its place. Even the
-- first projection is excluded, although closing z preserves x.
private
  identity : ∀ t → Rel i s j t t
  identity (k-sort x) = R.level x
  identity (k-var x) = R.var x
  identity (k-global x) = R.global x
  identity k-unit = R.star
  identity k-unit-ty = R.unit
  identity (k-pi a b) = R.pi (identity a) (identity b)
  identity (k-sigma a b) = R.sigma (identity a) (identity b)
  identity (k-lam a b) = R.lam (identity a) (identity b)
  identity (k-app a b) = R.app (identity a) (identity b)
  identity (k-fst a) = R.fst (identity a)
  identity (k-snd a) = R.snd (identity a)
  identity (k-pair a b c) = R.pair (identity a) (identity b) (identity c)

  relational : ∀ {a b : KTm V} → Rel i s j a b → (D : KTm (Lift V)) →
               Rel i s j (cut a D) (cut b D)
  relational q D = R.plug (R.maps (λ _ → refl) (λ _ → refl)
    (λ { bound → q ; (free x) → R.var x })) (identity D)

  variable-result : ∀ {v : V} → Rel i s j a (k-var v) → a ≡ k-var v
  variable-result (R.var _) = refl

  finish : ∀ {v : V} → a S.≈ b → Steps i a (k-var v) → Steps i b (k-var v)
  finish {i = stock} h q = S.to-stock (F.to-normal (λ ()) (S.via (S.back h) (S.forward (S.from-stock q))))
  finish {i = plus-compute} h q = G.to-normal (λ ()) (J.via (J.back (J.stock h)) (J.forward q))

  const : KTm V → KTm V
  const t = k-lam k-unit-ty (k-lam k-unit-ty (up (up t)))

  returns : ∀ t (x y : KTm V) → apply (const t) x y S.≈ t
  returns t x y = S.via (compute (up (up t)) x y) (S.by-eq
    (trans (subst-rename-fusion _ free (up t))
    (trans (subst-rename-fusion _ free t) (subst-id t))))

  clean : ∀ (D : KTm (Lift V)) x y t →
          subst (one (const t)) (cut (apply here (up x) (up y)) (rename (lift-ren free) D)) S.≈ cut t D
  clean D x y t = S.via (S.by-eq (trans (subst-comp (one (const t))
    (one (apply here (up x) (up y))) (rename (lift-ren free) D))
    (subst-rename-fusion _ (lift-ren free) D))) (B.sub agreement D)
    where
    agreement : B.Agree (((one (const t)) ∘s one (apply here (up x) (up y))) ∘ lift-ren free) (one t)
    agreement bound = returns t _ _
    agreement (free _) = S.same

independent : ∀ {p v : V} {z x y} (D : KTm (Lift V)) → Avoids i z →
              Steps i (cut (C (A p) z x y) D) (k-var v) →
              ∀ t → Steps i (cut t D) (k-var v)
independent {i = i} {p = p} {v} {z} {x} {y} D h r t with
    Sim.back (split id-sub (λ _ → refl)) (relational body (rename (lift-ren free) D)) run
  where
  avoid : Avoids i (up z)
  avoid e q = h e (lower (move (one k-unit) q))
    where
    lower : Steps i (cut k-unit (up z)) k-unit → Steps i z k-unit
    lower rewrite drop k-unit z = λ a → a

  body : Rel i bound (λ x → x) (apply here (up x) (up y)) (up (C (A p) z x y))
  body = R.full {p = free p} (original avoid) (identity _) (identity _)

  run : Steps i (cut (up (C (A p) z x y)) (rename (lift-ren free) D)) (k-var (free v))
  run rewrite sym (cut-rename free (C (A p) z x y) D) = weaken-step (move (k-var ∘ free) r)
    where
    weaken-step : ∀ {a} → Steps i (subst (k-var ∘ free) a) (k-var (free v)) →
                  Steps i (up a) (k-var (free v))
    weaken-step {a} q rewrite sym (rename-subst-fusion free id-sub a) | subst-id a = q
... | _ , m , q with variable-result q
...   | refl = finish (clean D x y t) (move (one (const t)) m)

two : ∀ {p v w : V} {z x y} (D : KTm (Lift V)) → Avoids i z →
      Steps i (cut (C (A p) z x y) D) (k-var v) →
      ∀ t → Steps i (cut t D) (k-var w) → v ≡ w
two {i = stock} D h r t q with S.unique (λ ()) (λ ())
  (S.via (S.back (S.forward (S.from-stock (independent D h r t)))) (S.forward (S.from-stock q)))
... | refl = refl
two {i = plus-compute} D h r t q with J.unique (λ ()) (λ ())
  (J.via (J.back (J.forward (independent D h r t))) (J.forward q))
... | refl = refl
