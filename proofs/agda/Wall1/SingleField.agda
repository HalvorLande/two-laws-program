{-# OPTIONS --safe --without-K #-}

-- A single live field C can pin the live reply H precisely when
-- H is a context applied to C or C is a context applied to H.
-- The two directions differ for construction of an actual reply.
module Wall1.SingleField where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Agda.Builtin.Unit using (tt)
open import LawV2.SelfContainmentGenerativity using
  (Fin; fzero; ¬_; ⊥-elim; _⊎_; inl; inr; _≤_; z≤n; s≤s; ≤-refl; ≤-trans;
   sym; trans; cong; subst)
open import Wall1.UnitFactors using
  (Form; pt; up; Live; eye; pad; fork; combine; _∙_; un-up; depth; additive)
open import Wall1.PositiveFields using (module Menu; leaves; positive; mass)
import Wall1.ReverseOrder as O

-- This relation is substitution into an outer context. In the
-- factorization t = a ∙ c the supplied field c is the right factor.
Factor : Live → Live → Set
Factor c t = Σ Live λ a → a ∙ c ≡ t

only : Live → Fin 1 → Form
only c _ = up c

-- Applies to any bigger menu as well, ignoring all other fields.
generate : ∀ {I : Set} (fields : I → Form) H (i : I) c →
           fields i ≡ up c → Factor c H → Menu.Direct fields H
generate fields H i c e (a , eq) = subst Plain eq (build a)
  where
  open Menu fields H
  Plain : Live → Set
  Plain t = Σ (Build t) λ p → ¬ Uses p
  build : ∀ a → Plain (a ∙ c)
  build eye = copy i e , (λ ())
  build (pad a) with build a
  ... | p , no = wrap p , no
  build (fork a b) with build a | build b
  ... | (p , no) | (q , no′) =
    fork′ p q , (λ { (inl u) → no u ; (inr v) → no′ v })

private
  extra : ∀ i j → i ≤ i + j
  extra zero j = z≤n
  extra (suc i) j = s≤s (extra i j)

  raise : ∀ i j → 1 ≤ j → suc i ≤ i + j
  raise zero j h = h
  raise (suc i) j h = s≤s (raise i j h)

  base : ∀ x y → mass x ≤ mass (combine x y)
  base x pt = ≤-refl
  base pt (up b) = z≤n
  base (up a) (up b) = extra _ _

  argument : ∀ x y → mass y ≤ mass (combine x y)
  argument x pt = z≤n
  argument pt (up b) = ≤-refl
  argument (up a) (up b) = O.pad _ _

  pair : ∀ {a b c d : Live} → a ≡ c → b ≡ d → fork a b ≡ fork c d
  pair refl refl = refl

module _ (C H : Live) where
  open Menu (only C) H hiding (necessary; sufficient)

  private
    plain : ∀ {t} (p : Build t) → ¬ Uses p → Factor C t
    plain supply no = ⊥-elim (no tt)
    plain (copy i e) _ = eye , un-up e
    plain (wrap p) no with plain p no
    ... | a , e = pad a , cong pad e
    plain (fork′ p q) no with plain p (λ u → no (inl u)) | plain q (λ u → no (inr u))
    ... | (a , e) | (b , f) = fork a b , pair e f

    -- Either the construction uses just H and constructors or a copy
    -- of C survives when the answer is dropped. A copy retains mass
    -- even where the enclosing R contracts.
    trace : ∀ {t} (p : Build t) → Factor H t ⊎ (leaves C ≤ mass (drop p))
    trace supply = inl (eye , refl)
    trace (copy i e) = inr (subst (λ a → leaves C ≤ leaves a) (un-up e) ≤-refl)
    trace (wrap p) with trace p
    ... | inl (a , e) = inl (pad a , cong pad e)
    ... | inr m = inr (≤-trans m (argument pt (drop p)))
    trace (fork′ p q) with trace p | trace q
    ... | inl (a , e) | inl (b , f) = inl (fork a b , pair e f)
    ... | inr m | _ = inr (≤-trans m (base (drop p) (drop q)))
    ... | inl _ | inr m = inr (≤-trans m (argument (drop p) (drop q)))

    answer-only : ∀ a → Σ (Build (a ∙ H)) Uses
    answer-only eye = supply , tt
    answer-only (pad a) with answer-only a
    ... | p , u = wrap p , u
    answer-only (fork a b) with answer-only a | answer-only b
    ... | (p , u) | (q , _) = fork′ p q , inl u

  direct : Direct → Factor C H
  direct (p , no) = plain p no

  encoded : Encoded (up C) → Factor H C
  encoded (p , u) with trace p
  ... | inl f = f
  ... | inr m = ⊥-elim (O.absurd (≤-trans (s≤s m)
         (≤-trans (raise (mass (drop p)) (leaves H) (positive H)) (charge p u))))

  necessary : Strict → Factor C H ⊎ Factor H C
  necessary s with Menu.necessary (only C) H s
  ... | inl d = inl (direct d)
  ... | inr (_ , u) = inr (encoded u)

  sufficient : Factor C H ⊎ Factor H C → Strict
  sufficient (inl f) = Menu.sufficient (only C) H
    (inl (generate (only C) H fzero C refl f))
  sufficient (inr (a , e)) = Menu.sufficient (only C) H
    (inr (fzero , subst (λ b → Encoded (up b)) e (answer-only a)))

-- The padded answer is enough to check H but cannot be used to
-- construct H with the field syntax. This holds for every live H.
check-pad : ∀ H → Menu.Strict (only (pad H)) H
check-pad H = sufficient (pad H) H (inr (pad eye , refl))

no-direct-pad : ∀ H → ¬ Menu.Direct (only (pad H)) H
no-direct-pad H d with direct (pad H) H d
... | a , e = O.absurd (subst (λ n → suc (depth H) ≤ n)
  (trans (sym (additive a (pad H))) (cong depth e))
  (O.pad (depth a) (suc (depth H))))
