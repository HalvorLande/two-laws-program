{-# OPTIONS --safe --without-K #-}

module Wall1.ReadoutReceiptFlow where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.GenericSubstitutionNaturality
open import Wall1.ReflectBackend using (Lookup; add; _×_; split; result)
open import Wall1.ReflectReduction using (Strict)
open import Wall1.ReflectAssignment using (app-cong)
open import Wall1.CompositionSyntax using (here; up; cut; one; drop; under)
import Wall1.ReflectReduction as D
import Wall1.ConsumerSyntax as K
import Wall1.SpecializeDiamond as S
open S using (_≈_; _↠_; via; same; by-eq; back; forward; respect; stop; step; stay; move)

open import Agda.Builtin.Nat using (Nat)
open import Wall1.ReadoutReceipt using (run; twice)
open import Wall1.ReadoutReceiptPrefix using (independent)
open import Wall1.CoverForward using (Presented)
open import Wall1.ReflectFixed using (Public; normal)
open import Wall1.CoverPrefix using (Name; prefix; P; ar; A; weight; count; valid; exactly-one; no-datum)
open import Wall1.CoverPrefixPanel using (place; template; erases; public-body)
open import Wall1.ForkLift using (to-normal)
import Wall1.CoverConversion as Conv
import Wall1.CoverErase as E
import Wall1.ReflectSelector as R

-- Flow t u records addition of transport applications to a term u.
-- It is a raw syntax relation, not an authorization of the equations.
-- Every added transport has both arguments. Substitution can duplicate
-- it, nest it under binders, or erase it before it runs.
data Flow : ∀ {V : Set} → KTm V → KTm V → Set₁ where
  plain : ∀ {V : Set} (t : KTm V) → Flow t t
  send : ∀ {V : Set} {a b : KTm V} T l F → Flow a b → Flow (run T l F a) b
  app : ∀ {V : Set} {f g a b : KTm V} → Flow f g → Flow a b → Flow (k-app f a) (k-app g b)
  lam : ∀ {V : Set} {A B : KTm V} {a b} → Flow A B → Flow a b → Flow (k-lam A a) (k-lam B b)
  compose : ∀ {V : Set} {t u v : KTm V} → Flow t u → Flow u v → Flow t v
  plug : ∀ {V W : Set} {t u : KTm V} {σ τ : Sub V W} → Flow t u →
         (∀ x → Flow (σ x) (τ x)) → Flow (subst σ t) (subst τ u)
  detour : ∀ {V : Set} {t u v : KTm V} → t ↠ u → Flow u v → Flow t v

private variable
  V W : Set
  t u r : KTm V
  α : V → Nat

erase : Flow t u → t ≈ u
erase (plain _) = same
erase (send T l F h) = via (forward (twice T l F _)) (erase h)
erase (app f a) = app-cong (erase f) (erase a)
erase (lam p q) = via (respect (λ e → S.lam e (stay _)) (erase p))
  (respect (S.lam (stay _)) (erase q))
erase (compose p q) = via (erase p) (erase q)
erase (plug {u = u} {σ = σ} p h) = via (move σ (erase p)) (Conv.sub (λ x → erase (h x)) u)
erase (detour p q) = via (forward p) (erase q)

-- Any further observer, of any raw shape, can be used here. The same
-- result applies to dependent occurrences in later types.
observe : Flow t u → ∀ (B : KTm (Lift _)) → cut t B ≈ cut u B
observe {t = t} {u} p B = Conv.sub {σ = one t} {τ = one u}
  (λ { bound → erase p ; (free i) → same }) B

later : Flow t u → ∀ (σ : Sub _ W) → Public α 0 (subst σ u) →
        subst σ t ↠ subst σ u
later p σ h = to-normal (normal h) (move σ (erase p))

settle : Flow t u → Public α 0 u → t ↠ u
settle p h = to-normal (normal h) (erase p)

-- At a public endpoint the raw upper bound is exact. This uses
-- confluence and normality only. It grants no right to issue a proof.
complete : Public α 0 u → t ≈ u → Flow t u
complete h q = detour (to-normal (normal h) q) (plain _)

-- With a public reference body, every public result
-- obtained by insertion of such transports has that exact syntax.
unique : Flow t u → Public α 0 u → Public α 0 r → t ≈ r → u ≡ r
unique h p q e = S.unique (normal p) (normal q) (via (back (erase h)) e)

unit-count : ∀ {t u r} → Flow t u → Public ar 0 u → Strict prefix u k-unit-ty →
             Public ar 0 r → t ≈ r → count weight r ≡ 0
unit-count h p d q e with unique h p q e
... | refl = no-datum valid refl p (D.embed d)

data-count : ∀ {t u r} → Flow t u → Public ar 0 u → Strict prefix u A →
             Public ar 0 r → t ≈ r → count weight r ≡ 1
data-count h p d q e with unique h p q e
... | refl = exactly-one p d

-- The same conclusion about uses is available even without a known
-- normal observer for the outcomes. It compares arbitrary substitutions
-- that agree only on the predicate and leave the four data names free.
invariant : ∀ {t u} {σ τ : Sub Name W} → Flow t u → Public ar 0 u →
            Strict prefix u k-unit-ty → σ P ≡ τ P → subst σ t ≈ subst τ t
invariant {σ = σ} {τ} h p d e =
  via (move σ (erase h))
    (via (by-eq (independent {ω = weight} {σ = σ} {τ} p (no-datum valid refl p (D.embed d))
      (λ { P _ → e ; N.v () ; N.w () ; N.x () ; N.y () })))
      (back (move τ (erase h))))
  where import Wall1.CoverPrefix as N

-- A test is still defective even if the raw selector body is not a
-- compiler image. Compute the stock representative only in the proof.
place-map : KTm Name → Sub R.Slot R.Slot
place-map t = E.install (template t)

private
  map-eq : ∀ {t u} → Flow t u → Conv.Agree (place-map t) (place-map u)
  map-eq h R.P = same
  map-eq h R.v = same
  map-eq h R.w = same
  map-eq h R.S = respect (S.lam (stay _) ∘ S.lam (stay _)) (respect (S.ren place) (erase h))
  map-eq h R.z = same
  map-eq h R.b = same

module Decorated {t u} (h : Flow t u) (p : Public ar 0 u) (d : Strict prefix u A) where
  equal : subst (place-map t) R.long ≈ subst (place-map t) E.mask
  equal = via (Conv.sub (map-eq h) R.long)
    (via (E.concealed (public-body p) (erases p d)) (back (Conv.sub (map-eq h) E.mask)))

  admitted : Presented R.ar (subst (place-map t) R.long)
  admitted with E.delivered (public-body p) (erases p d)
  ... | v , q , e = v , q , via (Conv.sub (map-eq h) R.long) e

-- This one generic counterexample works against all such tests,
-- including every subcollection restricted to typed receipts.
fails : (∀ {t T} → Strict E.L t T →
        (∀ {a b} → Flow a b → Public ar 0 b → Strict prefix b A →
                   Presented R.ar (subst (place-map a) t)) → Presented R.ar t) → K.Empty
fails h with h E.long-checks Decorated.admitted
... | u , p , e = R.invisible p e
