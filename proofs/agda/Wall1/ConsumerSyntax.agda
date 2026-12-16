{-# OPTIONS --safe --without-K #-}

module Wall1.ConsumerSyntax where

-- Use global 0 for the opaque eliminator E, reserving positive names for
-- other globals. A restriction on its *occurrences* in an expanded term
-- is different from forbidding the variables P, m or a general lambda.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.GenericSubstitutionNaturality

private
  variable V W : Set
           n : Nat

data Empty : Set where

section : KTm V → KTm V → KTm V
section p m = k-app (k-app (k-global 0) p) m

use : KTm V → KTm V → KTm V → KTm V
use p m = k-app (section p m)

one : KTm V → Sub (Lift V) V
one a bound = a
one a (free x) = k-var x

expand : KTm V → KTm V
expand f = k-lam k-unit-ty (k-app (rename free f) (k-var bound))

-- The two wrapper positions are deliberately distinguished.
unpack : (f : KTm V) (x : KTm V) →
  subst (one x) (rename free f) ≡ f
unpack f x = trans (subst-rename-fusion (one x) free f) (subst-id f)

-- Stock beta and projections. The extra constructor contraction is
-- optional and tests preservation even with this strengthening. A native
-- equation receipt does not extend the kernel conversion relation.
data Theory : Set where
  stock plus-compute : Theory

private variable i : Theory

data Step (i : Theory) {V : Set} : KTm V → KTm V → Set where
  beta : ∀ {A b a} → Step i (k-app (k-lam A b) a) (subst (one a) b)
  fstβ : ∀ {T a b} → Step i (k-fst (k-pair T a b)) a
  sndβ : ∀ {T a b} → Step i (k-snd (k-pair T a b)) b
  compute : i ≡ plus-compute → ∀ {p m} → Step i (use p m k-unit) m
  ap₁ : ∀ {f g x} → Step i f g → Step i (k-app f x) (k-app g x)
  ap₂ : ∀ {f x y} → Step i x y → Step i (k-app f x) (k-app f y)
  lam₁ : ∀ {a b t} → Step i a b → Step i (k-lam a t) (k-lam b t)
  lam₂ : ∀ {a t u} → Step i t u → Step i (k-lam a t) (k-lam a u)
  pi₁ : ∀ {a b t} → Step i a b → Step i (k-pi a t) (k-pi b t)
  pi₂ : ∀ {a t u} → Step i t u → Step i (k-pi a t) (k-pi a u)
  sum₁ : ∀ {a b t} → Step i a b → Step i (k-sigma a t) (k-sigma b t)
  sum₂ : ∀ {a t u} → Step i t u → Step i (k-sigma a t) (k-sigma a u)
  pair₀ : ∀ {A B a b} → Step i A B → Step i (k-pair A a b) (k-pair B a b)
  pair₁ : ∀ {A a b t} → Step i a b → Step i (k-pair A a t) (k-pair A b t)
  pair₂ : ∀ {A a b t} → Step i a b → Step i (k-pair A t a) (k-pair A t b)
  pr₁ : ∀ {a b} → Step i a b → Step i (k-fst a) (k-fst b)
  pr₂ : ∀ {a b} → Step i a b → Step i (k-snd a) (k-snd b)

data Steps (i : Theory) {V : Set} (s : KTm V) : KTm V → Set where
  done : Steps i s s
  more : ∀ {t u} → Step i s t → Steps i t u → Steps i s u

-- Application agrees by a real beta step, with no function eta rule.
applied : (f x : KTm V) → Step i (k-app (expand f) x) (k-app f x)
applied {i = i} f x = transport (unpack f x) beta
  where
  transport : ∀ {a b} → a ≡ b → Step i (k-app (expand f) x) (k-app a x) →
              Step i (k-app (expand f) x) (k-app b x)
  transport refl s = s

data Mode : Set where
  direct wrapped : Mode

data Permit (q : Mode) {V : Set} : KTm V → Set where
  any : q ≡ direct → ∀ {p} → Permit q p
  body : ∀ {A b} → Permit q (k-lam A b)

-- The wrapped interface allows *any* lambda motive, not only the
-- single eta expansion. It can choose its own body in each call.
module Access (q : Mode) where
  data OK {V : Set} : KTm V → Set where
    sort : OK (k-sort n)
    var : ∀ {x} → OK (k-var x)
    old : OK (k-global (suc n))
    pi : ∀ {a b} → OK a → OK b → OK (k-pi a b)
    sum : ∀ {a b} → OK a → OK b → OK (k-sigma a b)
    lam : ∀ {a b} → OK a → OK b → OK (k-lam a b)
    app : ∀ {f x} → OK f → OK x → OK (k-app f x)
    pair : ∀ {A a b} → OK A → OK a → OK b → OK (k-pair A a b)
    first : ∀ {a} → OK a → OK (k-fst a)
    second : ∀ {a} → OK a → OK (k-snd a)
    unitTy : OK k-unit-ty
    point : OK k-unit
    call : ∀ {p m x} → Permit q p → OK p → OK m → OK x → OK (use p m x)

  rename-ok : (ρ : V → W) {t : KTm V} → OK t → OK (rename ρ t)
  rename-ok ρ sort = sort
  rename-ok ρ var = var
  rename-ok ρ old = old
  rename-ok ρ (pi a b) = pi (rename-ok ρ a) (rename-ok (lift-ren ρ) b)
  rename-ok ρ (sum a b) = sum (rename-ok ρ a) (rename-ok (lift-ren ρ) b)
  rename-ok ρ (lam a b) = lam (rename-ok ρ a) (rename-ok (lift-ren ρ) b)
  rename-ok ρ (app a b) = app (rename-ok ρ a) (rename-ok ρ b)
  rename-ok ρ (pair a b c) = pair (rename-ok ρ a) (rename-ok ρ b) (rename-ok ρ c)
  rename-ok ρ (first a) = first (rename-ok ρ a)
  rename-ok ρ (second a) = second (rename-ok ρ a)
  rename-ok ρ unitTy = unitTy
  rename-ok ρ point = point
  rename-ok ρ (call (any d) a b c) = call (any d) (rename-ok ρ a) (rename-ok ρ b) (rename-ok ρ c)
  rename-ok ρ (call body a b c) = call body (rename-ok ρ a) (rename-ok ρ b) (rename-ok ρ c)

  Images : Sub V W → Set
  Images σ = ∀ x → OK (σ x)

  up : {σ : Sub V W} → Images σ → Images (lift-sub σ)
  up h bound = var
  up h (free x) = rename-ok free (h x)

  plug : {σ : Sub V W} {t : KTm V} → Images σ → OK t → OK (subst σ t)
  plug h sort = sort
  plug h (var {x}) = h x
  plug h old = old
  plug h (pi a b) = pi (plug h a) (plug (up h) b)
  plug h (sum a b) = sum (plug h a) (plug (up h) b)
  plug h (lam a b) = lam (plug h a) (plug (up h) b)
  plug h (app a b) = app (plug h a) (plug h b)
  plug h (pair a b c) = pair (plug h a) (plug h b) (plug h c)
  plug h (first a) = first (plug h a)
  plug h (second a) = second (plug h a)
  plug h unitTy = unitTy
  plug h point = point
  plug h (call (any d) a b c) = call (any d) (plug h a) (plug h b) (plug h c)
  plug h (call body a b c) = call body (plug h a) (plug h b) (plug h c)

  single : {a : KTm V} → OK a → Images (one a)
  single a bound = a
  single a (free x) = var

  keep : {a b : KTm V} → Permit q a → Step i a b → Permit q b
  keep (any d) s = any d
  keep body (lam₁ s) = body
  keep body (lam₂ s) = body

  closed : {a b : KTm V} → OK a → Step i a b → OK b
  closed (app (lam A b) a) beta = plug (single a) b
  closed (first (pair A a b)) fstβ = a
  closed (second (pair A a b)) sndβ = b
  closed (app (app (app () _) _) _) (compute d)
  closed (app f x) (ap₁ s) = app (closed f s) x
  closed (app f x) (ap₂ s) = app f (closed x s)
  closed (call h p m x) (compute d) = m
  closed (call h p m x) (ap₁ (ap₁ (ap₁ ())))
  closed (call h p m x) (ap₁ (ap₁ (ap₂ s))) = call (keep h s) (closed p s) m x
  closed (call h p m x) (ap₁ (ap₂ s)) = call h p (closed m s) x
  closed (call h p m x) (ap₂ s) = call h p m (closed x s)
  closed (lam a b) (lam₁ s) = lam (closed a s) b
  closed (lam a b) (lam₂ s) = lam a (closed b s)
  closed (pi a b) (pi₁ s) = pi (closed a s) b
  closed (pi a b) (pi₂ s) = pi a (closed b s)
  closed (sum a b) (sum₁ s) = sum (closed a s) b
  closed (sum a b) (sum₂ s) = sum a (closed b s)
  closed (pair a b c) (pair₀ s) = pair (closed a s) b c
  closed (pair a b c) (pair₁ s) = pair a (closed b s) c
  closed (pair a b c) (pair₂ s) = pair a b (closed c s)
  closed (first a) (pr₁ s) = first (closed a s)
  closed (second a) (pr₂ s) = second (closed a s)

  reduce : {a b : KTm V} → OK a → Steps i a b → OK b
  reduce a done = a
  reduce a (more s ss) = reduce (closed a s) ss

  -- Exact reachability of a specified reduct. No termination, confluence
  -- or equality decision procedure is assumed for untyped terms.
  Reaches : Theory → KTm V → Set
  Reaches {V} i t = Σ (KTm V) (λ a → Σ (OK a) (λ _ → Steps i a t))

  necessary : {t : KTm V} → Reaches i t → OK t
  necessary (a , h , ss) = reduce h ss

  sufficient : {t : KTm V} → OK t → Reaches i t
  sufficient {t = t} h = t , h , done

  no-section : {p m : KTm V} → OK (section p m) → Empty
  no-section (app (app () _) _)

  no-value-client : {p m k : KTm V} → Reaches i (k-app k (section p m)) → Empty
  no-value-client r with necessary r
  ... | app _ a = no-section a
  ... | call _ _ _ a = no-section a

  capture : {p m : KTm V} → Permit q p → OK p → OK m → OK (expand (section p m))
  capture (any d) a b = lam unitTy (call (any d) (rename-ok free a) (rename-ok free b) var)
  capture body a b = lam unitTy (call body (rename-ok free a) (rename-ok free b) var)
