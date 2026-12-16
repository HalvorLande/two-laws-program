{-# OPTIONS --safe --without-K #-}

module Wall1.ProjectSync where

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

import Wall1.FunIndexBackend as B
import Wall1.TransportJoin as J
import Wall1.TransportCongruence as G
open J using (_≈_)
open import Wall1.ProjectOld
open import Wall1.ReflectBackend using (_×_)
private variable
  r s z v w A H M : KTm V

open import Wall1.ReadoutReceiptObservation using (const)
open import Wall1.FunIndexPull using (pull)
open import Wall1.ProjectSub using (ren)

-- The three slots are independent. The middle type is weakened
-- into the function-valued motive along with its product.
skew : KTm V → KTm V → KTm V → KTm V → KTm V → KTm V → KTm V
skew A H M s x y =
  use (const k-unit-ty A) x (k-app (use (F H) (k-lam M k-unit) s) y)

data Stage {V : Set} (r x : KTm V) : KTm V → Set where
  open-code : ∀ {A H M s a y} → A ≈ H → A ≈ M → r ≈ s → x ≈ a →
              Stage r x (skew A H M s a y)
  at-point : r ≈ k-unit → ∀ {a} → Stage r x a

private
  advance : K.Step K.plus-compute a b → a ≈ b
  advance h = J.forward (K.more h K.done)

  one-slot : Stage r x a → K.Step K.plus-compute a b → Stage r x b
  one-slot (at-point p) _ = at-point p
  one-slot (open-code _ _ _ _) (K.ap₁ (K.ap₁ (K.ap₁ ())))
  one-slot (open-code _ _ _ _) (K.ap₁ (K.ap₁ (K.ap₂ (K.lam₁ ()))))
  one-slot (open-code {A} h m i q) (K.ap₁ (K.ap₁ (K.ap₂ (K.lam₂ p))))
    with pull free A p refl
  ... | _ , e , refl =
    open-code (J.via (J.back (advance e)) h) (J.via (J.back (advance e)) m) i q
  one-slot (open-code h m i q) (K.ap₁ (K.ap₂ p)) =
    open-code h m i (J.via q (advance p))
  one-slot (open-code h m i q) (K.ap₂ (K.ap₂ _)) = open-code h m i q
  one-slot (open-code h m i q) (K.ap₂ (K.ap₁ (K.compute _))) = at-point i
  one-slot (open-code h m i q) (K.ap₂ (K.ap₁ (K.ap₂ p))) =
    open-code h m (J.via i (advance p)) q
  one-slot (open-code h m i q) (K.ap₂ (K.ap₁ (K.ap₁ (K.ap₁ (K.ap₁ ())))))
  one-slot (open-code h m i q) (K.ap₂ (K.ap₁ (K.ap₁ (K.ap₁ (K.ap₂ (K.lam₁ ()))))))
  one-slot (open-code h m i q) (K.ap₂ (K.ap₁ (K.ap₁ (K.ap₁ (K.ap₂ (K.lam₂ (K.pi₂ ())))))))
  one-slot (open-code {_} {H} h m i q)
    (K.ap₂ (K.ap₁ (K.ap₁ (K.ap₁ (K.ap₂ (K.lam₂ (K.pi₁ p)))))))
    with pull free H p refl
  ... | _ , e , refl = open-code (J.via h (advance e)) m i q
  one-slot (open-code h m i q) (K.ap₂ (K.ap₁ (K.ap₁ (K.ap₂ (K.lam₂ ())))))
  one-slot (open-code h m i q) (K.ap₂ (K.ap₁ (K.ap₁ (K.ap₂ (K.lam₁ p))))) =
    open-code h (J.via m (advance p)) i q

track : Stage r x a → K.Steps K.plus-compute a b → Stage r x b
track h K.done = h
track h (K.more p ps) = track (one-slot h p) ps

three : A ≈ H → A ≈ M → Σ _ λ z → Steps A z × Steps H z × Steps M z
three (J.join _ l h) (J.join _ r m) with J.church-rosser l r
... | J.join _ p q = _ , embed (J.append l p) , embed (J.append h p) , embed (J.append m q)

synchronize : A ≈ H → A ≈ M → r ≈ s → Steps (R r (skew A H M s x y)) x
synchronize h m (J.join _ l k) with three h m
... | _ , p , q , v =
  append (inside (λ e → ap₁ (ap₂ e)) (embed l))
  (append (inside (λ e → ap₂ (ap₂ (ap₁ (ap₂ e)))) (embed k))
  (append (inside (λ e → ap₂ (ap₁ (ap₁ (ap₂ (lam₂ e))))) (inside (ren free) p))
  (append (inside (λ e → ap₂ (ap₂ (ap₁ (ap₁ (ap₁ (ap₂ (lam₂ (pi₁ e))))))))
    (inside (ren free) q))
  (append (inside (λ e → ap₂ (ap₂ (ap₁ (ap₁ (ap₂ (lam₁ e)))))) v)
    (once read)))))

at : r ≈ k-unit → a ≈ x → Join (R r a) x
at h (J.join _ q l) = join _
  (append (inside (λ e → ap₁ (ap₂ e)) (embed (G.to-normal (λ ()) h))) (more reset (embed q)))
  (embed l)

-- Conversion to a code suffices, even if no literal matching redex
-- is reachable. A point specialization can erase the syntax first.
recover : a ≈ C A r x y → Join (R r a) x
recover {A = A} {r} {x} {y} (J.join t p q)
  with track {a = C A r x y} (open-code J.same J.same J.same J.same) q
... | at-point h = at h (J.via (J.join t p q) (B.C-point h))
... | open-code h m i (J.join _ l k) = join _
  (append (inside ap₂ (embed p)) (append (synchronize h m i) (embed k))) (embed l)
