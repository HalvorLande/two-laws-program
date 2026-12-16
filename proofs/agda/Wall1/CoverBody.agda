{-# OPTIONS --safe --without-K #-}

module Wall1.CoverBody where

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

-- A path to a complete argument. Paths go under the motive binder.
-- In a public expression any occurrence of a name of arity zero
-- is at a complete position.
private variable
  V W Z : Set
  α : V → Nat
  δ : W → Nat
  n : Nat
  t : KTm V

data Uses {V : Set} (x : V) : KTm V → Set where
  hit : Uses x (k-var x)
  left : ∀ {f a} → Uses x f → Uses x (k-app f a)
  right : ∀ {f a} → Uses x a → Uses x (k-app f a)
  below : ∀ {A b} → Uses (free x) b → Uses x (k-lam A b)

record Both {Z : Set} (α : Z → Nat) (b : KTm (Lift (Lift Z))) : Set where
  constructor covers
  field
    body : Public (extend (extend α)) 0 b
    first : Uses (free bound) b
    second : Uses bound b
open Both public

-- A complete template taking both arguments must be an application.
-- In particular it cannot return a lambda, pair, global or bare type.
data Applied {V : Set} : KTm V → Set where
  applied : ∀ {f a} → Applied (k-app f a)

root : ∀ {b} → Both α b → Applied b
root (covers (P.name _) hit ())
root (covers (P.feed _ _) _ _) = applied

slots : (Z → V) → KTm V → KTm V → Sub (Lift (Lift Z)) V
slots i a b bound = b
slots i a b (free bound) = a
slots i a b (free (free z)) = k-var (i z)

fill : (Z → V) → KTm (Lift (Lift Z)) → KTm V → KTm V → KTm V
fill i t a b = subst (slots i a b) t

-- Take a public result apart even when the terms in the two holes
-- have not been shown public, or even normal.
record Respect {V W : Set} (α : V → Nat) (δ : W → Nat) (σ : Sub V W) : Set where
  field
    positive : ∀ x {k} → α x ≡ suc k → Public δ (suc k) (σ x)

above : ∀ {σ : Sub V W} → Respect α δ σ →
        Respect (extend α) (extend δ) (lift-sub σ)
Respect.positive (above h) bound ()
Respect.positive (above h) (free x) e = P.ren free (λ _ → refl) (Respect.positive h x e)

private
  cast : ∀ {A : Set} → K.Empty → A
  cast ()

  nonglobal : ∀ {t : KTm V} {n} → Public α n t → t ≡ k-global 0 → K.Empty
  nonglobal () refl

positive-app : ∀ {σ : Sub V W} {m} → Respect α δ σ → Public α n t →
               n ≡ suc m → subst σ t ≡ k-global 0 → K.Empty
positive-app h (P.name x) e u = nonglobal (Respect.positive h x e) u
positive-app h (P.motive _) _ ()
positive-app h (P.feed _ _) _ ()

split : ∀ {f a : KTm V} → (f ≡ k-global 0 → K.Empty) →
        Public α n (k-app f a) → Public α (suc n) f × Public α 0 a
split fail (P.motive _) = cast (fail refl)
split fail (P.feed p q) = p , q

arity-after : ∀ {σ : Sub V W} {m k} → Respect α δ σ →
              Public α n t → n ≡ suc k → Public δ m (subst σ t) → m ≡ n
arity-after h (P.name x) e q rewrite e = P.arity q (Respect.positive h x e)
arity-after h (P.motive p) e (P.feed () _)
arity-after h (P.motive p) e (P.motive q) = refl
arity-after h (P.feed p a) e r with split (positive-app h p refl) r
... | q , _ with arity-after h p refl q
... | refl = refl

down : ∀ {t : KTm V} → Public (extend α) 0 (C.up t) → Public α 0 t
down {α = α} {t = t} p = transport (C.drop k-unit t)
  (P.forward {σ = C.one k-unit} (λ { bound → P.star ; (free x) → P.name x }) p)
  where
  transport : ∀ {a b} → a ≡ b → Public α 0 a → Public α 0 b
  transport refl q = q

follow : ∀ {σ : Sub V W} {x} → Respect α δ σ → α x ≡ 0 →
         Uses x t → Public α n t → Public δ n (subst σ t) → Public δ 0 (σ x)
follow h e hit (P.name _) q rewrite e = q
follow h e (left u) (P.feed p a) r with split (positive-app h p refl) r
... | q , _ = follow h e u p q
follow h e (right u) (P.feed p a) r with split (positive-app h p refl) r
... | _ , b = follow h e u a b
follow h e (left ()) (P.motive _) _
follow h e (right (below u)) (P.motive p) (P.motive q) = down (follow (above h) e u p q)
follow h e (right (below u)) (P.motive p) (P.feed () _)

-- The result can parse only at arity zero.
extract : ∀ {i : V → W} {a b T} → (∀ x → α x ≡ δ (i x)) → Both α T →
          Public δ n (fill i T a b) → (n ≡ 0) × Public δ 0 a × Public δ 0 b
extract {α = α} {δ = δ} {i = i} {a} {b} h p q = read (body p) (root p) q (first p) (second p)
  where
  ok : Respect (extend (extend α)) δ (slots i a b)
  Respect.positive ok bound ()
  Respect.positive ok (free bound) ()
  Respect.positive ok (free (free z)) e = transP (trans (sym e) (h z)) (P.name (i z))
    where
    transP : ∀ {n m t} → n ≡ m → Public δ m t → Public δ n t
    transP refl u = u
  read : ∀ {t n} → Public (extend (extend α)) 0 t → Applied t →
         Public δ n (fill i t a b) → Uses (free bound) t → Uses bound t →
         (n ≡ 0) × Public δ 0 a × Public δ 0 b
  read (P.feed f x) applied q u v with split (positive-app ok f refl) q
  ... | g , _ with arity-after ok f refl g
  ... | refl = refl , follow ok refl u (P.feed f x) q , follow ok refl v (P.feed f x) q
