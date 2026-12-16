{-# OPTIONS --safe --without-K #-}

module Wall1.ForkFactor where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.GenericSubstitutionNaturality
open import Wall1.SpecializeDiamond
import Wall1.ConsumerSyntax as K
import Wall1.CompositionSyntax as C
import Wall1.SpecializeInert as I
open import Wall1.SpecializeMaps using (_≃_; replace; apps)
open import Wall1.SpecializeInspect using (Decision; yes; no)
open import Wall1.ForkTree
import Wall1.ForkLift as L


private variable
  V W : Set
  s t : Tree

action : Tree → KTm V → KTm V
action t g = k-lam k-unit-ty (k-app (C.up g) (pat t))

family : V → Tree → KTm V
family p t = action t (k-var p)

clean : (p : V) (t : Tree) → Normal (family p t)
clean p t (K.lam₁ ())
clean p t (K.lam₂ (K.ap₁ ()))
clean p t (K.lam₂ (K.ap₂ q)) = I.inert-normal (inert t) q

change : (σ : Sub V W) (p : V) (t : Tree) → subst σ (family p t) ≡ action t (σ p)
change σ p t = cong (λ a → k-lam k-unit-ty (k-app (C.up (σ p)) a))
                   (subst-eval (lift-sub σ) t (k-var bound))

private
  template : KTm V → KTm (Lift V)
  template g = k-app (C.up g) (k-var bound)

  act : (t : Tree) (g : KTm V) →
        k-lam k-unit-ty (subst (swap t) (template g)) ≡ action t g
  act t g = cong (λ a → k-lam k-unit-ty (k-app a (pat t)))
      (trans (subst-rename-fusion (swap t) free g)
        (trans (sym (subst-rename-fusion id-sub free g)) (subst-id _)))

-- Necessity for *any* raw post-map. The target is normal. No
-- hypothesis about the existence of a normal form of σ p is needed.
necessary : (σ : Sub V W) (p : V) (q : W) (t s : Tree) →
            subst σ (family p t) ≈ family q s → Builds t s
necessary σ p q t s h with L.lift-body {σ = swap t} (quiet t)
  (template (σ p)) (clean q s)
  (via (by-eq (trans (act t (σ p)) (sym (change σ p t)))) h)
... | (v , e) = image-body t s q v e

private
  replace-index : ∀ (t c : Tree) (q : V) →
    C.cut (pat t) (rename (lift-ren free) (k-app (k-var (free q)) (pat c))) ≡
    k-app (k-var (free q)) (pat (c [ t ]))
  replace-index t c q =
    trans (subst-rename-fusion (C.one (pat t)) (lift-ren free)
            (k-app (k-var (free q)) (pat c)))
      (cong (k-app (k-var (free q)))
        (trans (subst-eval (C.one (pat t) ∘ lift-ren free) c (k-var bound))
               (compose c t (k-var bound))))

substitute : (t c : Tree) (q : V) → action t (family q c) ≈ family q (c [ t ])
substitute t c q = via (forward (step (lam unitTy (beta (stay _) (stay _))) stop))
                       (by-eq (cong (k-lam k-unit-ty) (replace-index t c q)))

-- The generic pair of entries is a family and its selected method.
-- A fresh target method has type P(s(*)) in the target telescope.
data Slot : Set where P m : Slot

assign : Tree → Sub Slot Slot
assign t P = family P t
assign t m = k-var m

Factor : Tree → Tree → Set
Factor t s = Σ (Sub Slot Slot) (λ σ → (σ ∘s assign t) ≃ assign s)

construct : Builds t s → Factor t s
construct {t} e with extract e
... | (c , refl) = assign c , λ { P → via (by-eq (change (assign c) P t)) (substitute t c P)
                               ; m → same }

invert : Factor t s → Builds t s
invert {t} {s} (σ , h) = necessary σ P P t s (h P)

factor? : (t s : Tree) → Decision (Factor t s)
factor? t s with build? t s
... | yes h = yes (construct h)
... | no f = no (f ∘ invert)

-- A successful factor carries the method type and every open use.
carry : (t s : Tree) (σ : Sub Slot Slot) → (σ ∘s assign t) ≃ assign s →
        (x : KTm Slot) → subst σ (subst (assign t) x) ≈ subst (assign s) x
carry t s σ h x = via (by-eq (subst-comp σ (assign t) x)) (replace h x)

method-type : (t s : Tree) (σ : Sub Slot Slot) → (σ ∘s assign t) ≃ assign s →
  subst σ (k-app (family P t) k-unit) ≈ k-app (family P s) k-unit
method-type t s σ h = carry t s σ h (k-app (k-var P) k-unit)
