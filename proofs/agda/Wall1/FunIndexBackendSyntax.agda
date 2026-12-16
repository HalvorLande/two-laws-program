{-# OPTIONS --safe --without-K #-}

module Wall1.FunIndexBackendSyntax where

-- A source grammar scoped over the actual names of a context. Even a
-- finite name space is allowed. Locals introduced by binders have zero
-- arity. A contextual call is a single constructor with its complete
-- argument vector. Ordinary object application is a separate constructor.
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import LawV2.GenericSubstitutionNaturality
open import Wall1.ReflectFixed using (extend)
open import Wall1.FunIndexPublic using (Public; Presented)
import Wall1.FunIndexPublic as P
import Wall1.ConsumerSyntax as K

private variable
  V : Set
  α : V → Nat
  n : Nat
  t : KTm V
  i : K.Theory

mutual
  data Expr {V : Set} (α : V → Nat) : Set where
    sort : Nat → Expr α
    call : (x : V) → Args α (α x) → Expr α
    unit point : Expr α
    elim : Expr (extend α) → Expr α → Expr α → Expr α
    pi lam : Expr α → Expr (extend α) → Expr α
    app : Expr α → Expr α → Expr α

  data Args {V : Set} (α : V → Nat) : Nat → Set where
    nil : Args α zero
    cons : ∀ {n} → Expr α → Args α n → Args α (suc n)

mutual
  emit : ∀ {V} {α : V → Nat} → Expr α → KTm V
  emit (sort i) = k-sort i
  emit (call x as) = fill (k-var x) as
  emit unit = k-unit-ty
  emit point = k-unit
  emit (elim A m t) = K.use (k-lam k-unit-ty (emit A)) (emit m) (emit t)
  emit (pi A b) = k-pi (emit A) (emit b)
  emit (lam A b) = k-lam (emit A) (emit b)
  emit (app f a) = k-app (emit f) (emit a)

  fill : ∀ {V} {α : V → Nat} → KTm V → Args α n → KTm V
  fill t nil = t
  fill t (cons a as) = fill (k-app t (emit a)) as

mutual
  sound : ∀ (e : Expr α) → Public α 0 (emit e)
  sound (sort _) = P.level
  sound (call x as) = filled (P.var x) as
  sound unit = P.unit
  sound point = P.point
  sound (elim A m t) = P.call (sound A) (sound m) (sound t)
  sound (pi A b) = P.pi (sound A) (sound b)
  sound (lam A b) = P.lam (sound A) (sound b)
  sound (app f a) = P.app (sound f) (sound a)

  filled : Public α n t → (as : Args α n) → Public α 0 (fill t as)
  filled h nil = h
  filled h (cons a as) = filled (P.feed h (sound a)) as

Image : (V → Nat) → KTm V → Set
Image α t = Σ (Expr α) (λ e → emit e ≡ t)

-- The stack in this proof contains exactly the missing arguments of
-- a contextual call. Thus a prefix never has to be reified directly.
spine : Public α n t → (as : Args α n) → Image α (fill t as)
spine (P.var x) as = call x as , refl
spine (P.feed f a) as with spine a nil
... | e , refl = spine f (cons e as)
spine (P.level {i}) nil = sort i , refl
spine P.unit nil = unit , refl
spine P.point nil = point , refl
spine (P.call A m t) nil with spine A nil | spine m nil | spine t nil
... | a , refl | b , refl | c , refl = elim a b c , refl
spine (P.pi A b) nil with spine A nil | spine b nil
... | a , refl | c , refl = pi a c , refl
spine (P.lam A b) nil with spine A nil | spine b nil
... | a , refl | c , refl = lam a c , refl
spine (P.app f x) nil with spine f nil | spine x nil
... | g , refl | a , refl = app g a , refl

complete : Public α 0 t → Image α t
complete h = spine h nil

-- Presentation in either reduction system is exactly reachability
-- of the compiler image, without any stock typing assumption.
Reaches : K.Theory → (V → Nat) → KTm V → Set
Reaches i α t = Σ (Expr α) (λ e → K.Steps i t (emit e))

extract : Presented i α t → Reaches i α t
extract (_ , q , h) with complete h
... | e , refl = e , q

present : Reaches i α t → Presented i α t
present (e , q) = _ , q , sound e

-- Under a total Frame the same source also has the project's raw
-- spelling, using de Bruijn locals and absolute declaration numbers.
-- This bridge is optional. A Frame requires infinitely many slots.
import Wall1.ReflectSyntax as R
import Wall1.TransportAnchor as T
open import Wall1.ReflectShape using (Total; global-at; local-at; up)

private variable
  F : R.Frame V

spell-name : R.Name → R.List R.Expr → R.Expr
spell-name (R.slot i) as = R.meta i as
spell-name (R.pos i) _ = R.local i

mutual
  spell : ∀ {V} {α : V → Nat} → (V → R.Name) → Expr α → R.Expr
  spell r (sort i) = R.sort i
  spell r (call x as) = spell-name (r x) (spell-args r as)
  spell r unit = R.unit-type
  spell r point = R.point
  spell r (elim A m t) = R.elim (spell (R.under-name r) A) (spell r m) (spell r t)
  spell r (pi A b) = T.pi (spell r A) (spell (R.under-name r) b)
  spell r (lam A b) = T.lam (spell r A) (spell (R.under-name r) b)
  spell r (app f a) = T.app (spell r f) (spell r a)

  spell-args : ∀ {V} {α : V → Nat} → (V → R.Name) → Args α n → R.List R.Expr
  spell-args r nil = R.[]
  spell-args r (cons a as) = spell r a R.∷ spell-args r as

-- The final catch-all only totalizes the raw compiler on unsupported
-- expressions. No expression emitted by spell contains a sum or pair.
mutual
  code : R.Frame V → R.Expr → KTm V
  code F (R.sort i) = k-sort i
  code F (R.local i) = k-var (R.position F i)
  code F (R.meta i as) = feed F (k-var (R.global F i)) as
  code F R.unit-type = k-unit-ty
  code F R.point = k-unit
  code F (R.elim A m t) = K.use (k-lam k-unit-ty (code (R.fresh F) A)) (code F m) (code F t)
  code F (T.pi A b) = k-pi (code F A) (code (R.fresh F) b)
  code F (T.lam A b) = k-lam (code F A) (code (R.fresh F) b)
  code F (T.app f a) = k-app (code F f) (code F a)
  code F _ = k-unit

  feed : R.Frame V → KTm V → R.List R.Expr → KTm V
  feed F t R.[] = t
  feed F t (a R.∷ as) = feed F (k-app t (code F a)) as

mutual
  agrees : Total F α → (e : Expr α) → code F (spell (R.read F) e) ≡ emit e
  agrees h (sort _) = refl
  agrees {F = F} h (call x as) with h x
  ... | global-at i rewrite R.back-g F i = agrees* h _ as
  ... | local-at i q rewrite R.back-l F i | q with as
  ...   | nil = refl
  agrees h unit = refl
  agrees h point = refl
  agrees h (elim A m t) rewrite agrees (up h) A | agrees h m | agrees h t = refl
  agrees h (pi A b) rewrite agrees h A | agrees (up h) b = refl
  agrees h (lam A b) rewrite agrees h A | agrees (up h) b = refl
  agrees h (app f a) rewrite agrees h f | agrees h a = refl

  agrees* : Total F α → ∀ t (as : Args α n) → feed F t (spell-args (R.read F) as) ≡ fill t as
  agrees* h t nil = refl
  agrees* h t (cons a as) rewrite agrees h a = agrees* h _ as

-- Agreement with the existing compiler holds on every old Face,
-- independently of the arity discipline on the names.
open import Wall1.ReflectFusion using (binder)

mutual
  original : (F : R.Frame V) → ∀ {e} → R.Face e → code F e ≡ R.code F e
  original F R.universe = refl
  original F R.variable′ = refl
  original F (R.named as) = original* F _ as
  original F R.owner = refl
  original F R.star = refl
  original F (R.action {A} a b t)
    rewrite binder F A | original (R.fresh F) a | original F b | original F t = refl

  original* : (F : R.Frame V) → ∀ t {as} → R.Faces as →
              feed F t as ≡ R.feed (R.view F) t as
  original* F t R.[]ᶠ = refl
  original* F t (a R.∷ᶠ as) rewrite original F a = original* F _ as
