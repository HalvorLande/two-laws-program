{-# OPTIONS --safe --without-K #-}

module Wall1.FunIndexSimulation where

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import LawV2.GenericSubstitutionNaturality
open import Wall1.ReflectFixed using (extend)
open import Wall1.CompositionSyntax using (here; up)
import Wall1.ConsumerSyntax as K
open K using (Step; Steps; use; Empty; Theory; stock; plus-compute)

open import Wall1.FunIndexRelation
open import Wall1.FunIndexGuard
open import Wall1.FunIndexBackend using (C)
open import Wall1.FunIndexPull using (pull)
import Wall1.CompositionSyntax as D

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

-- In this implementation the only live positions are precisely
-- the index and the two arguments. The inner computation is ruled
-- out by the guard. Neither argument needs to be normal.
private
  data Change {V : Set} (i : Theory) (p : V) (z x y : KTm V) : KTm V → Set where
    inner : ∀ {u} → Step i z u → Change i p z x y (C (A p) u x y)
    left : ∀ {u} → Step i x u → Change i p z x y (C (A p) z u y)
    right : ∀ {u} → Step i y u → Change i p z x y (C (A p) z x u)

  none : ∀ {X : Set} → Empty → X
  none ()

  immobile : ∀ {p : V} → Step i (A p) u → Empty
  immobile (K.ap₁ ())
  immobile (K.ap₂ ())

  view : ∀ {p : V} {z x y t} → Avoids i z → Step i (C (A p) z x y) t → Change i p z x y t
  view h (K.ap₁ (K.ap₁ (K.ap₁ ())))
  view h (K.ap₁ (K.ap₁ (K.ap₂ (K.lam₁ ()))))
  view h (K.ap₁ (K.ap₁ (K.ap₂ (K.lam₂ r)))) = none (immobile r)
  view h (K.ap₁ (K.ap₂ r)) = left r
  view h (K.ap₂ (K.ap₂ r)) = right r
  view h (K.ap₂ (K.ap₁ (K.compute e))) = none (h e K.done)
  view h (K.ap₂ (K.ap₁ (K.ap₂ r))) = inner r
  view h (K.ap₂ (K.ap₁ (K.ap₁ (K.ap₂ (K.lam₁ r))))) = none (immobile r)
  view h (K.ap₂ (K.ap₁ (K.ap₁ (K.ap₂ (K.lam₂ ())))))
  view h (K.ap₂ (K.ap₁ (K.ap₁ (K.ap₁ (K.ap₁ ())))))
  view h (K.ap₂ (K.ap₁ (K.ap₁ (K.ap₁ (K.ap₂ (K.lam₁ ()))))))
  view h (K.ap₂ (K.ap₁ (K.ap₁ (K.ap₁ (K.ap₂ (K.lam₂ (K.pi₁ r))))))) = none (immobile r)
  view h (K.ap₂ (K.ap₁ (K.ap₁ (K.ap₁ (K.ap₂ (K.lam₂ (K.pi₂ ())))))))

-- Follow just the given instance computation. The source can stay
-- put when a newly supplied lambda contracts or the index develops.
back-step : Split j → Rel i s j a b → Step i b t →
            Σ _ λ u → Σ (Steps i a u) λ _ → Rel i s j u t
back-step h (app (lam p q) r) K.beta = _ , K.more K.beta K.done , cut q r
back-step h (app (head {p} {z} g) r) K.beta = _ , K.done , half {p = p}
  (along {a = z} (lift-sub (K.one _)) (λ _ → refl) g) r
back-step h (app (half {p} {z} {u = u} g q) r) (K.beta {a = a}) rewrite K.unpack u a =
  _ , K.done , full {p = p} (along {a = z} (K.one a) (λ _ → refl) g) q r
back-step h (fst (pair p q r)) K.fstβ = _ , K.more K.fstβ K.done , q
back-step h (snd (pair p q r)) K.sndβ = _ , K.more K.sndβ K.done , r
back-step h (app (app (app (global 0) _) q) star) (K.compute e) = _ , K.more (K.compute e) K.done , q
back-step h (pi p q) (K.pi₁ e) with back-step h p e
... | _ , m , a′ = _ , inside K.pi₁ m , pi a′ q
back-step h (pi p q) (K.pi₂ e) with back-step (above h) q e
... | _ , m , a′ = _ , inside K.pi₂ m , pi p a′
back-step h (lam p q) (K.lam₁ e) with back-step h p e
... | _ , m , a′ = _ , inside K.lam₁ m , lam a′ q
back-step h (lam p q) (K.lam₂ e) with back-step (above h) q e
... | _ , m , a′ = _ , inside K.lam₂ m , lam p a′
back-step h (sigma p q) (K.sum₁ e) with back-step h p e
... | _ , m , a′ = _ , inside K.sum₁ m , sigma a′ q
back-step h (sigma p q) (K.sum₂ e) with back-step (above h) q e
... | _ , m , a′ = _ , inside K.sum₂ m , sigma p a′
back-step h (pair p q r) (K.pair₀ e) with back-step h p e
... | _ , m , a′ = _ , inside K.pair₀ m , pair a′ q r
back-step h (pair p q r) (K.pair₁ e) with back-step h q e
... | _ , m , a′ = _ , inside K.pair₁ m , pair p a′ r
back-step h (pair p q r) (K.pair₂ e) with back-step h r e
... | _ , m , a′ = _ , inside K.pair₂ m , pair p q a′
back-step h (fst p) (K.pr₁ e) with back-step h p e
... | _ , m , a′ = _ , inside K.pr₁ m , fst a′
back-step h (snd p) (K.pr₂ e) with back-step h p e
... | _ , m , a′ = _ , inside K.pr₂ m , snd a′
back-step h (app p q) (K.ap₁ e) with back-step h p e
... | _ , m , a′ = _ , inside K.ap₁ m , app a′ q
back-step h (app p q) (K.ap₂ e) with back-step h q e
... | _ , m , a′ = _ , inside K.ap₂ m , app p a′
back-step h (head g) (K.lam₁ e) = none (immobile e)
back-step h (head g) (K.lam₂ (K.lam₁ e)) = none (immobile e)
back-step h (head {p} {z} g) (K.lam₂ (K.lam₂ e)) with view (safe {a = z} (above (above h)) g) e
... | inner r = _ , K.done , head {p = p} (step g r)
... | left ()
... | right ()
back-step h (half g q) (K.lam₁ e) = none (immobile e)
back-step h (half {p} {z} {u = u} g q) (K.lam₂ e) with view (safe {a = z} (above h) g) e
... | inner r = _ , K.done , half {p = p} (step g r) q
... | right ()
... | left r with pull free u r refl
...   | _ , k , refl with back-step h q k
...     | _ , m , a′ = _ , inside K.ap₂ m , half {p = p} g a′
back-step h (full {p} {z} g q r) e with view (safe {a = z} h g) e
... | inner k = _ , K.done , full {p = p} (step g k) q r
... | left k with back-step h q k
...   | _ , m , a′ = _ , inside (λ d → K.ap₁ (K.ap₂ d)) m , full {p = p} g a′ r
back-step h (full {p} {z} g q r) e | right k with back-step h r k
... | _ , m , a′ = _ , inside K.ap₂ m , full {p = p} g q a′

back : Split j → Rel i s j a b → Steps i b t →
       Σ _ λ u → Σ (Steps i a u) λ _ → Rel i s j u t
back h q K.done = _ , K.done , q
back h q (K.more k r) with back-step h q k
... | _ , m , a′ with back h a′ r
...   | _ , n , b′ = _ , append m n , b′
