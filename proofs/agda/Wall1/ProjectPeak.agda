{-# OPTIONS --safe --without-K #-}

module Wall1.ProjectPeak where

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import LawV2.GenericSubstitutionNaturality
open import Wall1.FunIndexBackend using (C; d; F; C-map)
import Wall1.ConsumerSyntax as K
open K using (use; Empty)

open import Wall1.ProjectStep
open import Wall1.CompositionSyntax using (up; here)
import Wall1.CompositionSyntax as D
import Wall1.SpecializeDiamond as S

private variable
  V W : Set
  a b c x y t u : KTm V

open import Wall1.ProjectSub using (pull; lift; ren; move)
private variable
  A r : KTm V

-- Each line traces one occurrence of the repeated type or index.
-- The motives store weakened copies. When one of them changes,
-- pull the step out of the binder before replaying the other copies.
point : Steps (C A k-unit x y) x
point = more (ap₂ (ap₁ compute)) (more (ap₂ beta) (once compute))

private
  extract : ∀ {p q r s : KTm V} → use p a r ≡ use q b s → a ≡ b
  extract refl = refl

resolve : Step (R r a) t → a ≡ C A r x y → Join x t
resolve read e with extract e
... | refl = same
resolve reset refl = back (forward point)
resolve (ap₁ (ap₁ ())) refl
resolve (ap₁ (ap₂ s)) refl = back (forward (more (ap₂ (ap₂ (ap₁ (ap₂ s)))) (once read)))
resolve (ap₂ (ap₁ (ap₁ (ap₁ ())))) refl
resolve (ap₂ (ap₁ (ap₁ (ap₂ (lam₁ ()))))) refl
resolve {A = A} (ap₂ (ap₁ (ap₁ (ap₂ (lam₂ s))))) refl with pull free lift A s refl
... | _ , h , refl = back (forward (
  more (ap₂ (ap₂ (ap₁ (ap₁ (ap₁ (ap₂ (lam₂ (pi₁ (ren free h)))))))))
  (more (ap₂ (ap₂ (ap₁ (ap₁ (ap₂ (lam₁ h)))))) (once read))))
resolve (ap₂ (ap₁ (ap₂ s))) refl = join _ (once s) (once read)
resolve (ap₂ (ap₂ (ap₂ s))) refl = back (forward (once read))
resolve (ap₂ (ap₂ (ap₁ compute))) refl = back (forward
  (more reset (more (ap₂ beta) (once compute))))
resolve (ap₂ (ap₂ (ap₁ (ap₂ s)))) refl = back (forward (more (ap₁ (ap₂ s)) (once read)))
resolve (ap₂ (ap₂ (ap₁ (ap₁ (ap₁ (ap₁ ())))))) refl
resolve (ap₂ (ap₂ (ap₁ (ap₁ (ap₁ (ap₂ (lam₁ ()))))))) refl
resolve (ap₂ (ap₂ (ap₁ (ap₁ (ap₁ (ap₂ (lam₂ (pi₂ ())))))))) refl
resolve {A = A} (ap₂ (ap₂ (ap₁ (ap₁ (ap₁ (ap₂ (lam₂ (pi₁ s)))))))) refl with pull free lift A s refl
... | _ , h , refl = back (forward (
  more (ap₂ (ap₁ (ap₁ (ap₂ (lam₂ (ren free h))))))
  (more (ap₂ (ap₂ (ap₁ (ap₁ (ap₂ (lam₁ h)))))) (once read))))
resolve (ap₂ (ap₂ (ap₁ (ap₁ (ap₂ (lam₂ ())))))) refl
resolve (ap₂ (ap₂ (ap₁ (ap₁ (ap₂ (lam₁ h)))))) refl = back (forward (
  more (ap₂ (ap₁ (ap₁ (ap₂ (lam₂ (ren free h))))))
  (more (ap₂ (ap₂ (ap₁ (ap₁ (ap₁ (ap₂ (lam₂ (pi₁ (ren free h))))))))) (once read))))

-- Arguments need not be values and may contain as many R's as desired.
together : Step r u → Steps (R r (C A r x y)) (R u (C A u x y))
together h = more (ap₁ (ap₂ h)) (once (ap₂ (ap₂ (ap₁ (ap₂ h)))))
