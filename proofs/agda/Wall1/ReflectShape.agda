{-# OPTIONS --safe --without-K #-}

-- A complete public spine supplies a source expression. In a layout
-- where the generic normal body already has the required backend type,
-- even a single fixed-prefix syntactic sample suffices for reflection.
module Wall1.ReflectShape where

open import Wall1.ReflectSyntax
open import Wall1.ReflectBackend using (Has; Lookup; _×_; change)
open import Wall1.ReflectLayout using (Layout)
open import Wall1.ReflectTyping using (reflect)
open import Wall1.ReflectReadback using (read-at; recover)
open import Wall1.ReflectFusion using (binder)
open import Wall1.ReflectGuard using (at-typed)
import Wall1.ReflectFixed as P
import Wall1.SpecializeDiamond as D
import Wall1.ConsumerSyntax as K
import Wall1.ReflectSample as Sample
open import Wall1.ForkLift using (to-normal)

private variable
  V W : Set
  n : Nat

-- Every backend name is a slot or a local. Local positions have no
-- parameters. At a slot the actual telescope arity is checked by
-- ReflectTyping.reflect, independently of this numerical profile.
data Located {V : Set} (F : Frame V) (α : V → Nat) : V → Set where
  global-at : ∀ i → Located F α (global F i)
  local-at : ∀ i → α (position F i) ≡ zero → Located F α (position F i)

Total : Frame V → (V → Nat) → Set
Total F α = ∀ x → Located F α x

arity : (Nat → Nat) → Name → Nat
arity a (slot i) = a i
arity a (pos i) = 0

base : ∀ a → Total initial (arity a)
base a (slot i) = global-at i
base a (pos i) = local-at i refl

up : ∀ {F : Frame V} {α} → Total F α → Total (fresh F) (P.extend α)
up h bound = local-at zero refl
up h (free x) with h x
... | global-at i = global-at i
... | local-at i e = local-at (suc i) e

-- A partial spine has exactly n further expressions in its stack.
data Stack : Nat → List Expr → Set where
  empty-stack : Stack 0 []
  put : ∀ {a as n} → Face a → Stack n as → Stack (suc n) (a ∷ as)

faces : ∀ {n as} → Stack n as → Faces as
faces empty-stack = []ᶠ
faces (put a as) = a ∷ᶠ faces as

Spelled : Frame V → KTm V → Set
Spelled F t = Σ _ λ e → Face e × (code F e ≡ t)

private
  variable-spine : ∀ {F : Frame V} {α x as} → Located F α x → Stack (α x) as →
                   Spelled F (feed (view F) (k-var x) as)
  variable-spine (global-at i) args = _ , named (faces args) , refl
  variable-spine (local-at i e) args rewrite e with args
  ... | empty-stack = local i , variable′ , refl

spine : ∀ {F : Frame V} {α n t as} → Total F α → P.Public α n t →
        Stack n as → Spelled F (feed (view F) t as)
spine h (P.name i) args = variable-spine (h i) args
spine h P.unit empty-stack = unit-type , owner , refl
spine h P.star empty-stack = point , star , refl
spine h (P.level {i}) empty-stack = sort i , universe , refl
spine {F = F} h (P.motive m) (put b (put x empty-stack))
  with spine (up h) m empty-stack
... | A , a , refl rewrite sym (binder F A) = _ , action a b x , refl
spine h (P.feed f q) args with spine h q empty-stack
... | a , p , refl = spine h f (put p args)

-- The existing decoder is a right inverse on the complete grammar.
readable : ∀ {F : Frame V} {α t} → Total F α → P.Public α 0 t →
           Face (read-at (read F) t []) × (code F (read-at (read F) t []) ≡ t)
readable {F = F} h p with spine h p empty-stack
... | e , f , refl rewrite recover F f = f , refl

-- The sample only certifies shape. The type comparison is required
-- before specialization. There is no inference of typing from a
-- single instantiated judgment. No cumulativity is added to Has.
reconstruct : ∀ {Γ Δ} {F : Frame V} {L α δ A t T} {σ : Sub V W} {u} →
              Layout Γ Δ F L → Total F α → P.Fixed α δ σ →
              D.Normal t → Has L t T → Face A → T D.≈ code F A →
              P.Public δ 0 u → subst σ t D.≈ u →
              Σ Expr (λ e → Face e × (code F e ≡ t) × Der basic Γ Δ e A)
reconstruct w h s n d a eq p q with spine h (at-typed s n d p q) empty-stack
... | e , f , refl = e , f , refl , reflect w f a (change d eq)

-- A redex already present before substitution survives as a redex at
-- the same position. Only the existence of the step is needed here.
private
  persists : ∀ (σ : Sub V W) {t a} → K.Step K.stock t a →
             D.Normal (subst σ t) → K.Empty
  persists σ K.beta n = n K.beta
  persists σ K.fstβ n = n K.fstβ
  persists σ K.sndβ n = n K.sndβ
  persists σ (K.ap₁ p) n = persists σ p (λ q → n (K.ap₁ q))
  persists σ (K.ap₂ p) n = persists σ p (λ q → n (K.ap₂ q))
  persists σ (K.pi₁ p) n = persists σ p (λ q → n (K.pi₁ q))
  persists σ (K.pi₂ p) n = persists (lift-sub σ) p (λ q → n (K.pi₂ q))
  persists σ (K.sum₁ p) n = persists σ p (λ q → n (K.sum₁ q))
  persists σ (K.sum₂ p) n = persists (lift-sub σ) p (λ q → n (K.sum₂ q))
  persists σ (K.lam₁ p) n = persists σ p (λ q → n (K.lam₁ q))
  persists σ (K.lam₂ p) n = persists (lift-sub σ) p (λ q → n (K.lam₂ q))
  persists σ (K.pair₀ p) n = persists σ p (λ q → n (K.pair₀ q))
  persists σ (K.pair₁ p) n = persists σ p (λ q → n (K.pair₁ q))
  persists σ (K.pair₂ p) n = persists σ p (λ q → n (K.pair₂ q))
  persists σ (K.pr₁ p) n = persists σ p (λ q → n (K.pr₁ q))
  persists σ (K.pr₂ p) n = persists σ p (λ q → n (K.pr₂ q))

backward : (σ : Sub V W) {t : KTm V} → D.Normal (subst σ t) → D.Normal t
backward σ n redex = persists σ redex n

-- Start even with an unnormalized backend application t. A single
-- sample determines a normal reduct v of that particular t. Checking
-- that reduct at the generic telescope suffices. The recheck has no
-- obligation to supply a public expression or prove a reduction law.
single : ∀ {Γ Δ} {F : Frame V} {L α δ A t} {σ : Sub V W} {u} →
         Layout Γ Δ F L → Total F α → P.Fixed α δ σ →
         Face A → P.Public δ 0 u → subst σ t D.≈ u →
         Σ _ λ v → (t D.↠ v) × D.Normal v × (subst σ v ≡ u) ×
           (Has L v (code F A) →
              Σ Expr (λ e → Face e × (code F e ≡ v) × Der basic Γ Δ e A))
single {t = t} {σ = σ} w h s a p q
  with Sample.pull-many s t (to-normal (P.normal p) q)
... | v , r , refl = v , r , backward σ (P.normal p) , refl ,
    (λ d → reconstruct w h s (backward σ (P.normal p)) d a D.same p D.same)
