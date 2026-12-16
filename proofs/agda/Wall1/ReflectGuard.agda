{-# OPTIONS --safe --without-K #-}

-- Put the sample and compiler arguments together. The only annotation
-- that an arbitrary first-order substitution could repair is excluded
-- by inversion of that one E application. No restriction on motives
-- away from an E position follows or is needed.
module Wall1.ReflectGuard where

open import Wall1.ReflectSyntax
import Agda.Builtin.Sigma as Pair
open import Wall1.ReflectBackend using (Has; Lookup; _×_; split)
open import Wall1.ReflectReadback using (read-at; decode)
open import Wall1.ReflectFusion using (binder)
import Wall1.ReflectBackend as B
import Wall1.ReflectFixed as F
import Wall1.ReflectSample as S
import LawV2.GenericSubstitutionNaturality as G
import Wall1.SpecializeDiamond as D
import Wall1.ConsumerSyntax as K

private variable
  V W : Set
  α : V → Nat
  δ : W → Nat
  L : Lookup V
  e T t : KTm V
  σ : Sub V W
  n : Nat

private
  unit-domain : ∀ {A b} → Has L (k-app (k-global 0) (k-lam A b)) T → A D.≈ k-unit-ty
  unit-domain (B.app (B.global-E p) (B.fn h q) _) =
    Pair.fst (split (D.via q (D.back (Pair.fst (split p)))))
  unit-domain (B.app (B.global-E _) (B.other ()) _)
  unit-domain (B.app (B.other ()) _ _)
  unit-domain (B.other ())

guard : ∀ {V W} {L : Lookup V} {t T : KTm V} (σ : Sub V W) →
        D.Normal t → Has L t T → F.Guard σ t
guard σ n (B.sort-of _) = G.tt
guard σ n (B.ref _ _) = G.tt
guard σ n (B.owner-of _) = G.tt
guard σ n (B.point-of _) = G.tt
guard σ n (B.global-E _) = G.tt
guard σ n (B.fn b _) = guard (lift-sub σ) (λ q → n (K.lam₂ q)) b
guard {L = L} {T = T} σ n h@(B.app {f} {a} f′ a′ _) =
  guard σ (λ q → n (K.ap₁ q)) f′ , guard σ (λ q → n (K.ap₂ q)) a′ , domain f a n h
  where
  domain : ∀ f a → D.Normal (k-app f a) → Has L (k-app f a) T →
    ∀ {A b} → f ≡ k-global 0 → a ≡ k-lam A b → subst σ A ≡ k-unit-ty → A ≡ k-unit-ty
  domain _ _ n h refl refl _ =
    D.unique (λ q → n (K.ap₂ (K.lam₁ q))) (λ ()) (unit-domain h)
guard σ n (B.other B.pi) = G.tt
guard σ n (B.other B.sigma) = G.tt
guard σ n (B.other B.pair) = G.tt
guard σ n (B.other B.fst) = G.tt
guard σ n (B.other B.snd) = G.tt
guard σ n (B.other B.foreign) = G.tt

-- Consequently no extra annotation or no-type-image condition is
-- needed for a checked normal source term. Typing here belongs to the
-- source. Neither a typing theorem for arbitrary reducts nor reflection
-- of typing from the observed image is assumed.
at-typed : ∀ {V W} {L : Lookup V} {t T : KTm V} {u : KTm W}
             {α δ n} {σ : Sub V W} →
           F.Fixed α δ σ → D.Normal t → Has L t T →
           F.Public δ n u → subst σ t D.≈ u → F.Public α n t
at-typed {σ = σ} h n d = S.at-normal h n (guard σ n d)
