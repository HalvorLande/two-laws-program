{-# OPTIONS --safe --without-K #-}

module Wall1.FunIndexReflection where

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import LawV2.GenericSubstitutionNaturality
open import Wall1.ReflectFixed using (extend)
open import Wall1.CompositionSyntax using (here; up)
import Wall1.ConsumerSyntax as K
open K using (Step; Steps; use; Empty; Theory; stock; plus-compute)

open import Wall1.FunIndexPublic
open import Wall1.FunIndexGuard
open import Wall1.FunIndexSimulation using (back)
open import Wall1.FunIndexRelation using (Rel; A; start)
open import Wall1.FunIndexBackend using (C)
import Wall1.FunIndexRelation as R
import Wall1.CompositionSyntax as D

private variable
  V W : Set
  a b t u : KTm V
  α δ : V → Nat
  n : Nat
  i : Theory

private variable
  Z : Set
  s : Z
  j : Z → V

-- Remove the pending binder. No arbitrary public assignment is
-- needed. Use the public point at the single arity-zero position.
lower : Public (extend α) 0 (up a) → Public α 0 a
lower {α = α} {a} h = shift (plug (single point) h)
  where
  shift : Public α 0 (subst (K.one k-unit) (up a)) → Public α 0 a
  shift rewrite K.unpack a k-unit = λ p → p

-- Reading a lambda with domain Unit at a motive cannot have come
-- from either of the new selector lambdas. Both have domain P(*).
invert : α (j s) ≡ 0 → Rel i s j a b → Public α n b → Public α n a
invert h (R.var x) p = p
invert h R.star p = p
invert h R.unit p = p
invert h (R.level _) p = p
invert h (R.app p q) (app a b) = app (invert h p a) (invert h q b)
invert h (R.app p q) (feed a b) = feed (invert h p a) (invert h q b)
invert h (R.app (R.app (R.app (R.global 0) (R.lam R.unit b)) q) r) (call a u v) =
  call (invert h b a) (invert h q u) (invert h r v)
invert h (R.pi p q) (pi a b) = pi (invert h p a) (invert h q b)
invert h (R.lam p q) (lam a b) = lam (invert h p a) (invert h q b)
invert h (R.head g) (lam a b) = cast (sym h)
invert h (R.half g p) (lam a b) = app (cast (sym h)) (invert h p (lower (method b)))
invert h (R.full _ _ _) (feed (feed (feed () _) _) _)
invert h (R.full _ _ _) (app (feed (feed () _) _) _)
invert h (R.full _ _ _) (app (app (feed () _) _) _)
invert h (R.full _ _ _) (app (app (app () _) _) _)
invert h (R.full g p q) (call a b c) = app (app (cast (sym h)) (invert h p b))
  (invert h q (argument c))

-- Relative to any set of permanent names. The distinguished name
-- already has arity zero here, as after contextual reification.
pullback : Split j → α (j s) ≡ 0 → Rel i s j a b → Presented i α b → Presented i α a
pullback d h r (_ , q , p) with back d r q
... | _ , m , r′ = _ , m , invert h r′ p

code : V → KTm V → KTm V
code p z = start p (up (up z))

public-C : ∀ {p : V} {z x y} → α p ≡ 1 → Public α 0 z → Public α 0 x → Public α 0 y →
           Public α 0 (C (A p) z x y)
public-C h a b c = call (feed (cast (sym h)) point) b
  (app (call (pi (feed (cast (sym h)) point) unit)
    (lam (feed (cast (sym h)) point) point) a) c)

public-code : ∀ {p : V} {z} → α p ≡ 1 → Public α 0 z → Public α 0 (code p z)
public-code {p = p} h a = lam (feed (cast (sym h)) point)
  (lam (feed (cast (sym h)) point) (public-C {p = free (free p)} h
   (ren free (λ _ → refl) (ren free (λ _ → refl) a)) (var _) (var _)))

data Dec {V : Set} (s v : V) : Set where
  hit : v ≡ s → Dec s v
  miss : (v ≡ s → Empty) → Dec s v

-- The initial simultaneous substitution on arbitrary raw syntax.
begin : ∀ {τ : Sub V V} → (∀ v → Rel i s (λ x → x) (k-var v) (τ v)) →
        ∀ t → Rel i s (λ x → x) t (subst τ t)
begin {i = i} {s = s} {τ = τ} q t = go (λ x → x) τ q t
  where
  go : ∀ {W} (k : _ → W) (δ : Sub W W) → (∀ v → Rel i s k (k-var v) (δ v)) →
       ∀ t → Rel i s k t (subst δ t)
  go k δ h (k-var x) = h x
  go k δ h (k-global x) = R.global x
  go k δ h (k-sort x) = R.level x
  go k δ h k-unit = R.star
  go k δ h k-unit-ty = R.unit
  go k δ h (k-app a b) = R.app (go k δ h a) (go k δ h b)
  go k δ h (k-fst a) = R.fst (go k δ h a)
  go k δ h (k-snd a) = R.snd (go k δ h a)
  go k δ h (k-pair a b c) = R.pair (go k δ h a) (go k δ h b) (go k δ h c)
  go k δ h (k-pi a b) = R.pi (go k δ h a) (go (higher k) (lift-sub δ)
    (λ { bound → R.var _ ; (free v) → R.ren free (λ _ → refl) (h v) }) b)
  go k δ h (k-lam a b) = R.lam (go k δ h a) (go (higher k) (lift-sub δ)
    (λ { bound → R.var _ ; (free v) → R.ren free (λ _ → refl) (h v) }) b)
  go k δ h (k-sigma a b) = R.sigma (go k δ h a) (go (higher k) (lift-sub δ)
    (λ { bound → R.var _ ; (free v) → R.ren free (λ _ → refl) (h v) }) b)

module Row {V : Set} (i : Theory) (α : V → Nat) (s p : V)
           (arity : α s ≡ 0) (family : α p ≡ 1)
           (z : KTm V) (σ : Sub V V) (at-s : σ s ≡ code p z)
           (fixed : ∀ v → (v ≡ s → Empty) → σ v ≡ k-var v)
           (decide : ∀ v → Dec s v) where
  fits : Public α 0 z → Fits α α σ
  fits q v with decide v
  ... | hit refl rewrite arity | at-s = public-code {p = p} family q
  ... | miss n rewrite fixed v n = var v

  forward : ∀ {t} → Public α 0 z → Presented i α t → Presented i α (subst σ t)
  forward q (_ , h , u) = _ , move σ h , plug (fits q) u

  relation : Avoids i z → ∀ v → Rel i s (λ x → x) (k-var v) (σ v)
  relation q v with decide v
  ... | miss n rewrite fixed v n = R.var _
  ... | hit refl rewrite at-s = R.head {p = p}
    (weaken {a = up z} free (λ _ → refl)
      (weaken {a = z} free (λ _ → refl) (original q)))

  reflect : ∀ {t} → Avoids i z → Presented i α (subst σ t) → Presented i α t
  reflect {t} h q = pullback (split id-sub (λ _ → refl)) arity r q
    where
    r : Rel i s (λ x → x) t (subst σ t)
    r = begin (relation h) t
