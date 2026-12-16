{-# OPTIONS --safe --without-K #-}

module Wall1.TransportGuard where

-- Mark a single family variable. Its first application must have an
-- argument in the image of t. No assumption on occurrences deeper
-- inside that argument is needed. This weaker invariant suffices.
open import Agda.Builtin.Equality using (_≡_; refl)
open import LawV2.GenericSubstitutionNaturality
open import Wall1.ForkTree using (Tree; eval; subst-eval)
open import Wall1.TransportJoin using (_≈_; same; via; forward)
open import Wall1.TransportCongruence using (ren; move; by-eq)
open import Wall1.ConsumerSyntax using (Empty; Step; Steps; plus-compute; use; one)
import Wall1.ConsumerSyntax as K
import Wall1.CompositionSyntax as C

private variable
  V W : Set
  i : V
  j : W
  t : Tree

data Good (t : Tree) {V : Set} (i : V) : KTm V → Set where
  atom : ∀ {j} → (j ≡ i → Empty) → Good t i (k-var j)
  sort : ∀ {n} → Good t i (k-sort n)
  glob : ∀ {n} → Good t i (k-global n)
  pt : Good t i k-unit
  ty : Good t i k-unit-ty
  pi : ∀ {a b} → Good t i a → Good t (free i) b → Good t i (k-pi a b)
  sig : ∀ {a b} → Good t i a → Good t (free i) b → Good t i (k-sigma a b)
  lam : ∀ {a b} → Good t i a → Good t (free i) b → Good t i (k-lam a b)
  app : ∀ {a b} → Good t i a → Good t i b → Good t i (k-app a b)
  pair : ∀ {a b c} → Good t i a → Good t i b → Good t i c → Good t i (k-pair a b c)
  fst : ∀ {a} → Good t i a → Good t i (k-fst a)
  snd : ∀ {a} → Good t i a → Good t i (k-snd a)
  hit : ∀ {a} (x : KTm V) → eval t x ≈ a → Good t i (k-app (k-var i) a)

record Name (i : V) (j : W) (ρ : V → W) : Set where
  constructor name
  field
    at : ρ i ≡ j
    apart : ∀ {x} → ρ x ≡ j → x ≡ i

private
  inj : ∀ {V} {x y : V} → free x ≡ free y → x ≡ y
  inj refl = refl

  lift : ∀ {ρ : V → W} → Name i j ρ → Name (free i) (free j) (lift-ren ρ)
  lift (name h k) = name (cong free h) (λ { {bound} () ; {free x} e → cong free (k (inj e)) })

  under : (ρ : V → W) (t : Tree) (x : KTm V) → rename ρ (eval t x) ≡ eval t (rename ρ x)
  under ρ Wall1.ForkTree.hole x = refl
  under ρ Wall1.ForkTree.point x = refl
  under ρ (Wall1.ForkTree.fork a b) x =
    cong₂ Wall1.ForkTree.op (under ρ a x) (under ρ b x)

  wk : {ρ : V → W} {x : KTm V} → Name i j ρ → Good t i x → Good t j (rename ρ x)
  wk (name _ k) (atom f) = atom (λ e → f (k e))
  wk h sort = sort
  wk h glob = glob
  wk h pt = pt
  wk h ty = ty
  wk h (pi a b) = pi (wk h a) (wk (lift h) b)
  wk h (sig a b) = sig (wk h a) (wk (lift h) b)
  wk h (lam a b) = lam (wk h a) (wk (lift h) b)
  wk h (app a b) = app (wk h a) (wk h b)
  wk h (pair a b c) = pair (wk h a) (wk h b) (wk h c)
  wk h (fst a) = fst (wk h a)
  wk h (snd a) = snd (wk h a)
  wk {t = t} {ρ = ρ} (name refl _) (hit x e) =
    hit (rename ρ x) (via (by-eq (sym (under ρ t x))) (ren ρ e))

weaken : ∀ {x : KTm V} → Good t i x → Good t (free i) (C.up x)
weaken = wk (name refl inj)

record Preserves (t : Tree) (i : V) (j : W) (σ : Sub V W) : Set where
  constructor preserves
  field
    here : σ i ≡ k-var j
    rest : ∀ {x} → (x ≡ i → Empty) → Good t j (σ x)

raised : {σ : Sub V W} → Preserves t i j σ → Preserves t (free i) (free j) (lift-sub σ)
raised (preserves p q) = preserves (cong C.up p)
  (λ { {bound} e → atom (λ ()) ; {free x} e → weaken (q (λ k → e (cong free k))) })

subst-good : ∀ {σ : Sub V W} {x} → Preserves t i j σ → Good t i x → Good t j (subst σ x)
subst-good (preserves _ h) (atom e) = h e
subst-good h sort = sort
subst-good h glob = glob
subst-good h ty = ty
subst-good h pt = pt
subst-good h (lam a b) = lam (subst-good h a) (subst-good (raised h) b)
subst-good h (pi a b) = pi (subst-good h a) (subst-good (raised h) b)
subst-good h (sig a b) = sig (subst-good h a) (subst-good (raised h) b)
subst-good h (app a b) = app (subst-good h a) (subst-good h b)
subst-good h (pair a b c) = pair (subst-good h a) (subst-good h b) (subst-good h c)
subst-good h (fst a) = fst (subst-good h a)
subst-good h (snd a) = snd (subst-good h a)
subst-good {t = t} {σ = σ} (preserves p _) (hit x e) rewrite p =
  hit (subst σ x) (via (by-eq (sym (subst-eval σ t x))) (move σ e))

up : {σ : Sub V W} → (∀ x → Good t j (σ x)) → (∀ x → Good t (free j) (lift-sub σ x))
up h bound = atom (λ ())
up h (free x) = weaken (h x)

-- A substitution which guards every free variable suffices for
-- arbitrary raw candidate replies, including untypable ones.
images : {σ : Sub V W} → (∀ x → Good t j (σ x)) → (z : KTm V) → Good t j (subst σ z)
images h (k-var x) = h x
images h (k-global _) = glob
images h (k-sort _) = sort
images h k-unit = pt
images h k-unit-ty = ty
images h (k-lam a b) = lam (images h a) (images (up h) b)
images h (k-pi a b) = pi (images h a) (images (up h) b)
images h (k-sigma a b) = sig (images h a) (images (up h) b)
images h (k-app a b) = app (images h a) (images h b)
images h (k-pair a b c) = pair (images h a) (images h b) (images h c)
images h (k-fst a) = fst (images h a)
images h (k-snd a) = snd (images h a)

private
  cut : ∀ {a : KTm V} → Good t i a → Preserves t (free i) i (one a)
  cut h = preserves refl (λ { {bound} _ → h ; {free x} e → atom (λ p → e (cong free p)) })

closed : ∀ {a b : KTm V} → Good t i a → Step plus-compute a b → Good t i b
closed (app (lam _ b) a) K.beta = subst-good (cut a) b
closed (fst (pair _ a _)) K.fstβ = a
closed (snd (pair _ _ b)) K.sndβ = b
closed (app (app (app glob _) b) _) (K.compute _) = b
closed (hit a e) (K.ap₁ ())
closed (hit a e) (K.ap₂ p) = hit a (via e (forward (K.more p K.done)))
closed (app f x) (K.ap₁ s) = app (closed f s) x
closed (app f x) (K.ap₂ s) = app f (closed x s)
closed (lam a b) (K.lam₁ s) = lam (closed a s) b
closed (lam a b) (K.lam₂ s) = lam a (closed b s)
closed (pi a b) (K.pi₁ s) = pi (closed a s) b
closed (pi a b) (K.pi₂ s) = pi a (closed b s)
closed (sig a b) (K.sum₁ s) = sig (closed a s) b
closed (sig a b) (K.sum₂ s) = sig a (closed b s)
closed (pair a b c) (K.pair₀ s) = pair (closed a s) b c
closed (pair a b c) (K.pair₁ s) = pair a (closed b s) c
closed (pair a b c) (K.pair₂ s) = pair a b (closed c s)
closed (fst a) (K.pr₁ s) = fst (closed a s)
closed (snd a) (K.pr₂ s) = snd (closed a s)

reduce : ∀ {a b : KTm V} → Good t i a → Steps plus-compute a b → Good t i b
reduce h K.done = h
reduce h (K.more p q) = reduce (closed h p) q
