{-# OPTIONS --safe --without-K #-}

module Wall1.CoverConversion where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import LawV2.GenericSubstitutionNaturality
open import Wall1.ReflectFixed using (Public; extend)
open import Wall1.ReflectBackend using (_×_)
import Wall1.ReflectFixed as P
import Wall1.CompositionSyntax as C
import Wall1.ConsumerSyntax as K
import Wall1.SpecializeDiamond as S

-- The coverage condition can be checked on stock representatives.
-- No literal form of an implementation is imposed before reduction.
open import Wall1.CoverGuard using (reflect; Safe; preserve)
open import Wall1.CoverImage using (Run; allowed)
open import Wall1.CoverForward using (Presented; Allowed)
open import Wall1.ReflectAssignment using (app-cong)
import Wall1.ReflectReduction as D
import Wall1.ReflectBackend as B
open S using (_≈_; same; back; via; respect; stay)
private variable
  V W : Set
  σ τ : Sub V W

Agree : Sub V W → Sub V W → Set
Agree σ τ = ∀ x → σ x ≈ τ x

lift : Agree σ τ → Agree (lift-sub σ) (lift-sub τ)
lift h bound = same
lift h (free x) = respect (S.ren free) (h x)

sub : Agree σ τ → ∀ t → subst σ t ≈ subst τ t
sub h (k-var x) = h x
sub h (k-sort n) = same
sub h k-unit = same
sub h k-unit-ty = same
sub h (k-global n) = same
sub h (k-app f a) = app-cong (sub h f) (sub h a)
sub h (k-pi A t) = via (respect (λ p → S.pi p (stay _)) (sub h A))
  (respect (S.pi (stay _)) (sub (lift h) t))
sub h (k-lam A t) = via (respect (λ p → S.lam p (stay _)) (sub h A))
  (respect (S.lam (stay _)) (sub (lift h) t))
sub h (k-sigma A t) = via (respect (λ p → S.sig p (stay _)) (sub h A))
  (respect (S.sig (stay _)) (sub (lift h) t))
sub h (k-pair A a b) = via (respect (λ p → S.pair p (stay _) (stay _)) (sub h A))
  (via (respect (λ p → S.pair (stay _) p (stay _)) (sub h a))
    (respect (S.pair (stay _) (stay _)) (sub h b)))
sub h (k-fst p) = respect S.first (sub h p)
sub h (k-snd p) = respect S.second (sub h p)

-- Lift prior to testing a dependent entry.
under : ∀ n → Agree σ τ → Agree (liftN-sub n σ) (liftN-sub n τ)
under zero h = h
under (suc n) h = under n (lift h)

transfer : ∀ {α} → Agree σ τ → ∀ t → Presented α (subst σ t) → Presented α (subst τ t)
transfer h t (u , p , e) = u , p , via (back (sub h t)) e

module Test {V : Set} {L : B.Lookup V} {α M} {σ τ : Sub V V}
            (g : Safe L M id) (h : Run α M τ) (e : Agree σ τ) where
  backward : ∀ {t A} → D.Strict L t A → Presented α (subst σ t) → Presented α t
  backward {t} d p = reflect g h d (transfer e t p)

  forward : ∀ {t} → Presented α t → Presented α (subst σ t)
  forward {t} p = transfer {σ = τ} {τ = σ} (λ x → back (e x)) t (preserve (allowed h) p)
