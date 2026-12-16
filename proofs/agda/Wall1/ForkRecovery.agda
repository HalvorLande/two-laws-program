{-# OPTIONS --safe --without-K #-}

module Wall1.ForkRecovery where

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Agda.Builtin.List as L using (List)
open import LawV2.GenericSubstitutionNaturality using (cong; cong₂; trans; sym)
open import LawV2.SelfContainmentGenerativity using (Fin; Injective; _≤_; z≤n; s≤s; fzero; fsuc)
open import Wall1.ForkView hiding (sufficient; back)
open import Wall1.ForkCost

open import Wall1.ForkMenu using (Determines; free; necessary-cost)
open import Wall1.ForkViewActual
open import LawV2.GenericSubstitutionNaturality using (KTm; Sub; subst; _∘s_; subst-comp)
open import Wall1.SpecializeDiamond using (Normal; _≈_; via; back; by-eq; unique) renaming (move to along)
open import Wall1.SpecializeMaps using (_≃_; replace; normal) renaming (correct to image-ok)

module Recovery {V : Set} {p : V} {b : KTm V} (r : Profile) (ok : Normal b)
                (c d : Change p b) (n : Nat) where
  module A = Observe r ok c
  module B = Observe r ok d
  s = A.plan n
  t = B.plan n
  X = KTm (Change.Target c)
  Y = KTm (Change.Target d)

  respond : X → Fin (cost r s t) → Y
  respond x k = B.result (decode-with s t (read-start r n x) k)

  exact : (w : Word r n) → respond (A.result w) (send s t w) ≡ B.result w
  exact w = trans (cong (λ x → B.result (decode-with s t x (send s t w))) (A.read-result w))
    (trans (cong B.result (upper s t w)) (B.render w))

  minimal : ∀ {k} (f : Word r n → Fin k) →
            (∀ x y → A.result x ≡ A.result y → f x ≡ f y → B.result x ≡ B.result y) →
            cost r s t ≤ k
  minimal f h = least {r = r} s t f (λ x y e p → B.backward x y (h x y (A.forward x y e) p))

  sufficient : cost r s t ≤ 1 → (w : Word r n) →
               B.result (read-start r n (A.result w)) ≡ B.result w
  sufficient h w = trans (cong B.result (A.read-result w))
    (B.forward (see s w) w (again s t h w))
    where open import Wall1.ForkMenu using (again)

  required : (f : X → Y) → (∀ (w : Word r n) → f (A.result w) ≡ B.result w) → cost r s t ≤ 1
  required f h = necessary-cost {r = r} s t (λ x y e → B.backward x y
    (trans (sym (h x)) (trans (cong f (A.forward x y e)) (h y))))

  -- The global map criterion is sufficient even when the first image
  -- is not itself in the three-letter source language.
  module Post (ρ : Sub (Change.Target c) (Change.Target d))
              (factor : (ρ ∘s Change.σ c) ≃ Change.σ d) where
    applies : (w : Word r n) → subst ρ (A.result w) ≈ B.result w
    applies w = via (back (along ρ (image-ok (A.A.start w))))
      (via (by-eq (subst-comp ρ (Change.σ c) (A.A.F.build w b)))
        (via (replace factor (A.A.F.build w b)) (image-ok (B.A.start w))))

    preserves : (x y : Word r n) → A.result x ≡ A.result y → B.result x ≡ B.result y
    preserves x y e = unique (normal (B.A.start x)) (normal (B.A.start y))
      (via (back (applies x)) (via (by-eq (cong (subst ρ) e)) (applies y)))

    no-extra : cost r s t ≤ 1
    no-extra = necessary-cost {r = r} s t (λ x y e → B.backward x y (preserves x y (A.forward x y e)))
