{-# OPTIONS --safe --without-K #-}

module Wall1.FunIndexPublic where

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import LawV2.GenericSubstitutionNaturality
open import Wall1.ReflectFixed using (extend)
open import Wall1.CompositionSyntax using (here; up)
import Wall1.ConsumerSyntax as K
open K using (Step; Steps; use; Empty; Theory; stock; plus-compute)

private variable
  V W : Set
  a b t u : KTm V
  α δ : V → Nat
  n : Nat
  i : Theory

-- Four Unit grants plus Functions. A contextual name must receive all
-- its declared arguments before ordinary object application can begin.
-- The head of a Unit call is available only with the compiler's wrapper.
data Public {V : Set} (α : V → Nat) : Nat → KTm V → Set where
  level : ∀ {j} → Public α 0 (k-sort j)
  unit : Public α 0 k-unit-ty
  point : Public α 0 k-unit
  var : ∀ x → Public α (α x) (k-var x)
  feed : ∀ {n f a} → Public α (suc n) f → Public α 0 a → Public α n (k-app f a)
  app : ∀ {f a} → Public α 0 f → Public α 0 a → Public α 0 (k-app f a)
  lam : ∀ {A b} → Public α 0 A → Public (extend α) 0 b → Public α 0 (k-lam A b)
  pi : ∀ {A b} → Public α 0 A → Public (extend α) 0 b → Public α 0 (k-pi A b)
  call : ∀ {B m t} → Public (extend α) 0 B → Public α 0 m → Public α 0 t →
         Public α 0 (use (k-lam k-unit-ty B) m t)

-- Any successful public reduct is a witness. This is also equivalent
-- to having a common reduct with a public expression, by closure.
Presented : Theory → (V → Nat) → KTm V → Set
Presented {V} i α t = Σ (KTm V) (λ u → Σ (Steps i t u) (λ _ → Public α 0 u))

give : Public α 0 a → Presented i α a
give p = _ , K.done , p

cast : ∀ {x} → n ≡ α x → Public α n (k-var x)
cast refl = var _

ren : ∀ {δ : W → Nat} (r : V → W) → (∀ x → α x ≡ δ (r x)) →
      Public α n t → Public δ n (rename r t)
ren r h level = level
ren r h unit = unit
ren r h point = point
ren r h (var x) = cast (h x)
ren r h (app p q) = app (ren r h p) (ren r h q)
ren r h (feed p q) = feed (ren r h p) (ren r h q)
ren r h (pi p q) = pi (ren r h p) (ren (lift-ren r) (λ { bound → refl ; (free x) → h x }) q)
ren r h (lam p q) = lam (ren r h p) (ren (lift-ren r) (λ { bound → refl ; (free x) → h x }) q)
ren r h (call p q m) = call (ren (lift-ren r) (λ { bound → refl ; (free x) → h x }) p)
                           (ren r h q) (ren r h m)

Fits : (V → Nat) → (W → Nat) → Sub V W → Set
Fits α δ σ = ∀ x → Public δ (α x) (σ x)

lift : ∀ {δ : W → Nat} {σ : Sub V W} → Fits α δ σ → Fits (extend α) (extend δ) (lift-sub σ)
lift h bound = var _
lift h (free x) = ren free (λ _ → refl) (h x)

plug : ∀ {δ : W → Nat} {σ : Sub V W} → Fits α δ σ → Public α n t → Public δ n (subst σ t)
plug h level = level
plug h unit = unit
plug h point = point
plug h (var x) = h x
plug h (app p q) = app (plug h p) (plug h q)
plug h (feed p q) = feed (plug h p) (plug h q)
plug h (pi p q) = pi (plug h p) (plug (lift h) q)
plug h (lam p q) = lam (plug h p) (plug (lift h) q)
plug h (call p q m) = call (plug (lift h) p) (plug h q) (plug h m)

single : Public α 0 a → Fits (extend α) α (K.one a)
single p bound = p
single p (free x) = var x

closed : Public α n t → Step i t u → Public α n u
closed (pi p q) (K.pi₁ s) = pi (closed p s) q
closed (pi p q) (K.pi₂ s) = pi p (closed q s)
closed (lam p q) (K.lam₁ s) = lam (closed p s) q
closed (lam p q) (K.lam₂ s) = lam p (closed q s)
closed (app (lam p q) a) K.beta = plug (single a) q
closed (app p q) (K.ap₁ s) = app (closed p s) q
closed (app p q) (K.ap₂ s) = app p (closed q s)
closed (feed () _) K.beta
closed (feed (feed (feed () _) _) _) (K.compute _)
closed (app (feed (feed () _) _) _) (K.compute _)
closed (app (app (feed () _) _) _) (K.compute _)
closed (app (app (app () _) _) _) (K.compute _)
closed (feed p q) (K.ap₁ s) = feed (closed p s) q
closed (feed p q) (K.ap₂ s) = feed p (closed q s)
closed (call p q m) (K.compute _) = q
closed (call p q m) (K.ap₁ (K.ap₁ (K.ap₁ ())))
closed (call p q m) (K.ap₁ (K.ap₁ (K.ap₂ (K.lam₁ ()))))
closed (call p q m) (K.ap₁ (K.ap₁ (K.ap₂ (K.lam₂ s)))) = call (closed p s) q m
closed (call p q m) (K.ap₁ (K.ap₂ s)) = call p (closed q s) m
closed (call p q m) (K.ap₂ s) = call p q (closed m s)

reduce : Public α n a → Steps i a b → Public α n b
reduce p K.done = p
reduce p (K.more s t) = reduce (closed p s) t

-- Extract the two data positions of any presented explicit Unit use.
method : ∀ {p m t : KTm V} → Public α n (use p m t) → Public α 0 m
method (call _ q _) = q
method (feed (feed (feed () _) _) _)
method (app (feed (feed () _) _) _)
method (app (app (feed () _) _) _)
method (app (app (app () _) _) _)

index : ∀ {p m t : KTm V} → Public α n (use p m t) → Public α 0 t
index (call _ _ q) = q
index (feed (feed (feed () _) _) _)
index (app (feed (feed () _) _) _)
index (app (app (feed () _) _) _)
index (app (app (app () _) _) _)

argument : ∀ {f a : KTm V} → Public α n (k-app f a) → Public α 0 a
argument (call _ _ q) = q
argument (feed _ q) = q
argument (app _ q) = q
