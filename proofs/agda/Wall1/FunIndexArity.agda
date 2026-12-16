{-# OPTIONS --safe --without-K #-}

module Wall1.FunIndexArity where

-- The contextual selector takes exactly two parameters. Its object
-- spelling has arity zero and takes two ordinary applications. On a
-- raw term in which every occurrence has both arguments, these two
-- views give equivalent presentation tests, even after reduction.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import LawV2.GenericSubstitutionNaturality
open import Wall1.ReflectFixed using (extend)
open import Wall1.ReflectSelector using (Slot; P; S; v; w; z; ar; choose; long; hidden) renaming (b to last-slot)
open import Wall1.FunIndexPublic using (Public; Presented)
import Wall1.FunIndexPublic as H
open import Wall1.FunIndexPanel using (reified)
import Wall1.ConsumerSyntax as K
open K using (Empty; Theory; Step; Steps)

private variable
  V W : Set
  s : V
  r : W
  t u a c : KTm V
  n m k : Nat
  i : Theory

data Two : Nat → Set where
  two : ∀ {n} → Two (suc (suc n))

-- n is the number of arguments already supplied outside this term
-- on the same application spine. Apart from the selected variable
-- no restriction of any kind is made on heads or arities.
data Sat {V : Set} (s : V) : Nat → KTm V → Set where
  var : ∀ {x n} → (x ≡ s → Two n) → Sat s n (k-var x)
  star : ∀ {n} → Sat s n k-unit
  owner : ∀ {n} → Sat s n k-unit-ty
  level : ∀ {n j} → Sat s n (k-sort j)
  global : ∀ {n j} → Sat s n (k-global j)
  app : ∀ {n f a} → Sat s (suc n) f → Sat s 0 a → Sat s n (k-app f a)
  lam : ∀ {n A b} → Sat s 0 A → Sat (free s) 0 b → Sat s n (k-lam A b)
  pi : ∀ {n A b} → Sat s 0 A → Sat (free s) 0 b → Sat s n (k-pi A b)
  sig : ∀ {n A b} → Sat s 0 A → Sat (free s) 0 b → Sat s n (k-sigma A b)
  pair : ∀ {n A a b} → Sat s 0 A → Sat s 0 a → Sat s 0 b → Sat s n (k-pair A a b)
  fst : ∀ {n t} → Sat s 0 t → Sat s n (k-fst t)
  snd : ∀ {n t} → Sat s 0 t → Sat s n (k-snd t)

Saturated : V → KTm V → Set
Saturated s = Sat s 0

private
  another : Sat s n t → Sat s (suc n) t
  another (var h) = var (λ e → inc (h e))
    where
    inc : ∀ {n} → Two n → Two (suc n)
    inc two = two
  another star = star
  another owner = owner
  another level = level
  another global = global
  another (app p q) = app (another p) q
  another (lam p q) = lam p q
  another (pi p q) = pi p q
  another (sig p q) = sig p q
  another (pair p q h) = pair p q h
  another (fst h) = fst h
  another (snd h) = snd h

  raise : ∀ n → Sat s 0 t → Sat s n t
  raise zero p = p
  raise (suc n) p = another (raise n p)

  Avoid : V → W → (V → W) → Set
  Avoid s r f = ∀ x → f x ≡ r → x ≡ s

  above : ∀ {f : V → W} {s r} → Avoid s r f → Avoid (free s) (free r) (lift-ren f)
  above h (free x) p = cong free (h x (cancel p))
    where
    cancel : ∀ {V} {a b : V} → free a ≡ free b → a ≡ b
    cancel refl = refl

  ren : ∀ {f : V → W} {s r n t} → Avoid s r f → Sat s n t → Sat r n (rename f t)
  ren h (var p) = var (p ∘ h _)
  ren h star = star
  ren h owner = owner
  ren h level = level
  ren h global = global
  ren h (app p q) = app (ren h p) (ren h q)
  ren h (pi p q) = pi (ren h p) (ren (above h) q)
  ren h (lam p q) = lam (ren h p) (ren (above h) q)
  ren h (sig p q) = sig (ren h p) (ren (above h) q)
  ren h (pair p q r) = pair (ren h p) (ren h q) (ren h r)
  ren h (fst p) = fst (ren h p)
  ren h (snd p) = snd (ren h p)

  Fits : V → W → Sub V W → Set
  Fits s r σ = ∀ {n} x → (x ≡ s → Two n) → Sat r n (σ x)

  lift : ∀ {s : V} {r : W} {σ} → Fits s r σ → Fits (free s) (free r) (lift-sub σ)
  lift h bound _ = var (λ ())
  lift h (free x) p = ren {f = free} (λ _ → λ { refl → refl }) (h x (p ∘ cong free))

  plug : ∀ {s : V} {r : W} {σ n t} → Fits s r σ → Sat s n t → Sat r n (subst σ t)
  plug h (var p) = h _ p
  plug h star = star
  plug h owner = owner
  plug h level = level
  plug h global = global
  plug h (app p q) = app (plug h p) (plug h q)
  plug h (pi p q) = pi (plug h p) (plug (lift h) q)
  plug h (lam p q) = lam (plug h p) (plug (lift h) q)
  plug h (sig p q) = sig (plug h p) (plug (lift h) q)
  plug h (pair p q r) = pair (plug h p) (plug h q) (plug h r)
  plug h (fst p) = fst (plug h p)
  plug h (snd p) = snd (plug h p)

  single : Sat s 0 t → Fits (free s) s (K.one t)
  single h {n} bound _ = raise n h
  single h (free x) p = var (p ∘ cong free)

step : Sat s n t → Step i t u → Sat s n u
step (app (lam _ q) p) K.beta = raise _ (plug (single p) q)
step (fst (pair _ p _)) K.fstβ = raise _ p
step (snd (pair _ _ q)) K.sndβ = raise _ q
step (app (app _ p) _) (K.compute _) = raise _ p
step (app p q) (K.ap₁ h) = app (step p h) q
step (app p q) (K.ap₂ h) = app p (step q h)
step (pi p q) (K.pi₁ h) = pi (step p h) q
step (pi p q) (K.pi₂ h) = pi p (step q h)
step (lam p q) (K.lam₁ h) = lam (step p h) q
step (lam p q) (K.lam₂ h) = lam p (step q h)
step (sig p q) (K.sum₁ h) = sig (step p h) q
step (sig p q) (K.sum₂ h) = sig p (step q h)
step (pair p q r) (K.pair₀ h) = pair (step p h) q r
step (pair p q r) (K.pair₁ h) = pair p (step q h) r
step (pair p q r) (K.pair₂ h) = pair p q (step r h)
step (fst p) (K.pr₁ h) = fst (step p h)
step (snd p) (K.pr₂ h) = snd (step p h)

preserve : Sat s n t → Steps i t u → Sat s n u
preserve h K.done = h
preserve h (K.more p q) = preserve (step h p) q

private
  variable
    α β : V → Nat

  data Change {V : Set} (s : V) : V → Nat → Nat → Set where
    unchanged : ∀ {x n} → Change s x n n
    binary : Change s s 2 0

  Profile : V → (V → Nat) → (V → Nat) → Set
  Profile s α β = ∀ x → Change s x (α x) (β x)

  profile : Profile S ar reified
  profile P = unchanged
  profile S = binary
  profile v = unchanged
  profile w = unchanged
  profile z = unchanged
  profile last-slot = unchanged

  shift : ∀ {V} {s x : V} {n m} → Change s x n m → Change (free s) (free x) n m
  shift unchanged = unchanged
  shift binary = binary

  under : Profile s α β → Profile (free s) (extend α) (extend β)
  under h bound = unchanged
  under h (free x) = shift (h x)

  -- On the way down a partially supplied binary contextual head
  -- already has a complete object reading.
  data Down {V : Set} (β : V → Nat) (n : Nat) (t : KTm V) : Set where
    fixed : Public β n t → Down β n t
    whole : Public β 0 t → Down β n t

  finish : Down β 0 t → Public β 0 t
  finish (fixed p) = p
  finish (whole p) = p

  name-down : ∀ {x i j} → Change s x i j → Public β j (k-var x) → Down β i (k-var x)
  name-down unchanged p = fixed p
  name-down binary p = whole p

  down : Profile s α β → Public α n t → Down β n t
  down h H.level = fixed H.level
  down h H.unit = fixed H.unit
  down h H.point = fixed H.point
  down h (H.var x) = name-down (h x) (H.var x)
  down h (H.feed p q) with down h p
  ... | fixed f = fixed (H.feed f (finish (down h q)))
  ... | whole f = whole (H.app f (finish (down h q)))
  down h (H.app p q) = fixed (H.app (finish (down h p)) (finish (down h q)))
  down h (H.pi p q) = fixed (H.pi (finish (down h p)) (finish (down (under h) q)))
  down h (H.lam p q) = fixed (H.lam (finish (down h p)) (finish (down (under h) q)))
  down h (H.call p q r) = fixed (H.call (finish (down (under h) p))
    (finish (down h q)) (finish (down h r)))

  -- In the reverse direction the only discrepancy is one or two
  -- required arguments. Saturation guarantees these are present.
  data Up {V : Set} (α : V → Nat) : Nat → Nat → KTm V → Set where
    fixed : ∀ {n k t} → Public α n t → Up α k n t
    first : ∀ {k t} → Public α 1 t → Up α (suc k) 0 t
    second : ∀ {k t} → Public α 2 t → Up α (suc (suc k)) 0 t

  ready : Up α 0 0 t → Public α 0 t
  ready (fixed p) = p

  name-up : ∀ {x s k j i} → Change s x i j → (x ≡ s → Two k) → Public α i (k-var x) → Up α k j (k-var x)
  name-up unchanged _ p = fixed p
  name-up binary q p with q refl
  ... | two = second p

  up : Profile s α β → Sat s k t → Public β n t → Up α k n t
  up h level H.level = fixed H.level
  up h owner H.unit = fixed H.unit
  up h star H.point = fixed H.point
  up h (var p) (H.var x) = name-up (h x) p (H.var x)
  up h (app a b) (H.feed p q) with up h a p
  ... | fixed f = fixed (H.feed f (ready (up h b q)))
  up h (app a b) (H.app p q) with up h a p
  ... | fixed f = fixed (H.app f (ready (up h b q)))
  ... | first f = fixed (H.feed f (ready (up h b q)))
  ... | second f = first (H.feed f (ready (up h b q)))
  up h (lam a b) (H.lam p q) = fixed (H.lam (ready (up h a p)) (ready (up (under h) b q)))
  up h (pi a b) (H.pi p q) = fixed (H.pi (ready (up h a p)) (ready (up (under h) b q)))
  up h (app (app (app global (lam owner a)) b) c) (H.call p q r) =
    fixed (H.call (ready (up (under h) a p)) (ready (up h b q)) (ready (up h c r)))

lower : ∀ {t} → Public ar 0 t → Public reified 0 t
lower p = finish (down profile p)

upgrade : ∀ {t} → Saturated S t → Public reified 0 t → Public ar 0 t
upgrade h p = ready (up profile h p)

lower-presented : ∀ {t} → Presented i ar t → Presented i reified t
lower-presented (_ , r , p) = _ , r , lower p

upgrade-presented : ∀ {t} → Saturated S t → Presented i reified t → Presented i ar t
upgrade-presented h (_ , r , p) = _ , r , upgrade (preserve h r) p

binary-call : ∀ {a c} → Saturated S a → Saturated S c → Saturated S (choose a c)
binary-call a c = app (app (var (λ _ → two)) a) c

example : ∀ {t} → Saturated S t → Saturated S (choose (k-var v) t)
example = binary-call (var (λ ()))

example-hidden : Saturated S (hidden (k-var z))
example-hidden = app (app (app (app global
  (lam owner (pi (app (var (λ ())) (var (λ ()))) (app (var (λ ())) star))))
  (lam (app (var (λ ())) star) (var (λ ())))) (var (λ ()))) (var (λ ()))

example-long : Saturated S long
example-long = example (binary-call example-hidden (var (λ ())))

-- Conversely, contextual arity two enforces the invariant on every
-- complete public expression. This derives an exact statement even
-- for inputs that are not yet saturated, provided a reduct is.
checked : α s ≡ 2 → Public α n t → Sat s n t
checked p H.level = level
checked p H.unit = owner
checked p H.point = star
checked p (H.var x) = var (λ { refl → bound-ok p })
  where
  bound-ok : ∀ {k} → k ≡ 2 → Two k
  bound-ok refl = two
checked p (H.app f a) = app (another (checked p f)) (checked p a)
checked p (H.feed f a) = app (checked p f) (checked p a)
checked p (H.pi A b) = pi (checked p A) (checked p b)
checked p (H.lam A b) = lam (checked p A) (checked p b)
checked p (H.call A m t) = app (app (app global (lam owner (checked p A))) (checked p m)) (checked p t)

open import Wall1.FunIndexGuard using (follow)

CanSaturate : Theory → KTm Slot → Set
CanSaturate i t = Σ _ (λ u → Σ (Steps i t u) (λ _ → Saturated S u))

necessary : ∀ {t} → Presented i ar t → CanSaturate i t
necessary (_ , r , p) = _ , r , checked refl p

-- The two witnesses need not be the same reduct. Confluence carries
-- the reified presentation along the path to the saturated witness.
sufficient : ∀ {t} → CanSaturate i t → Presented i reified t → Presented i ar t
sufficient (_ , r , h) p with upgrade-presented h (follow r p)
... | _ , q , a = _ , Wall1.FunIndexGuard.append r q , a

bare : ∀ i → Presented i reified (k-var S)
bare i = H.give (H.var S)

fails : Presented i ar (k-var S) → Empty
fails p with necessary p
... | _ , K.more () _ , _
... | _ , K.done , var h with h refl
... | ()
