{-# OPTIONS --safe --without-K #-}

module Wall1.CoverSimulation where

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

open import Wall1.CoverRelation
open import Wall1.CoverBody
open import Wall1.CoverDevelopment
open C using (up; here)
open S using (dev)
private variable
  V Z : Set
  α : Z → Nat
  M : Z → Set
  i : Z → V
  a b f g : KTm V

-- The image of a full application is always application-headed.
-- Thus a new head redex is possible at exactly two positions.
module Step {Z V : Set} {α : Z → Nat} {M : Z → Set} {i : Z → V}
            {δ : V → Nat} (h : ∀ x → α x ≡ δ (i x)) where

  double : ∀ {T} → Both α T → dev (start i T) ≡ start i T
  double p = dev-fill {α = extend (extend δ)} (higher (higher i)) h p (up here) here

  single : ∀ {T} → Both α T → ∀ u → dev (wait i T u) ≡ wait i T (dev u)
  single {T} p u = trans (dev-fill {α = extend δ} (higher i) h p (up u) here)
    (cong (λ a → fill (higher i) T a here) (dev-ren free u))

  fst-dev : ∀ {a b} → Rel α M i a b → Rel α M i (dev a) (dev b) →
            Rel α M i (dev (k-fst a)) (dev (k-fst b))
  fst-dev (var x) r = fst r
  fst-dev star r = fst r
  fst-dev unit r = fst r
  fst-dev (level n) r = fst r
  fst-dev (global n) r = fst r
  fst-dev (app p q) r = fst r
  fst-dev (pi p q) r = fst r
  fst-dev (lam p q) r = fst r
  fst-dev (sigma p q) r = fst r
  fst-dev (pair p q t) (pair _ u v) = u
  fst-dev (fst p) r = fst r
  fst-dev (snd p) r = fst r
  fst-dev (head m e h) r = fst r
  fst-dev (half m e h p) r = fst r
  fst-dev (full m e p q t) r with root p
  ... | applied = fst r

  snd-dev : ∀ {a b} → Rel α M i a b → Rel α M i (dev a) (dev b) →
            Rel α M i (dev (k-snd a)) (dev (k-snd b))
  snd-dev (var x) r = snd r
  snd-dev star r = snd r
  snd-dev unit r = snd r
  snd-dev (level n) r = snd r
  snd-dev (global n) r = snd r
  snd-dev (app p q) r = snd r
  snd-dev (pi p q) r = snd r
  snd-dev (lam p q) r = snd r
  snd-dev (sigma p q) r = snd r
  snd-dev (pair p q t) (pair _ u v) = v
  snd-dev (fst p) r = snd r
  snd-dev (snd p) r = snd r
  snd-dev (head m e h) r = snd r
  snd-dev (half m e h p) r = snd r
  snd-dev (full m e p q t) r with root p
  ... | applied = snd r

open Step

applied-dev : ∀ {T : KTm (Lift (Lift Z))} {i : Z → V} {u v b} →
              Applied T → dev (k-app (fill i T u v) b) ≡ k-app (dev (fill i T u v)) (dev b)
applied-dev applied = refl

cast : ∀ {c} → b ≡ c → Rel α M i a c → Rel α M i a b
cast refl p = p

develop : ∀ {δ : V → Nat} → (∀ x → α x ≡ δ (i x)) →
          Rel α M i a b → Rel α M i (dev a) (dev b)
develop h (var x) = var x
develop h unit = unit
develop h star = star
develop h (level n) = level n
develop h (global n) = global n
develop {δ = δ} h (app r@(var x) z) = app (develop {δ = δ} h r) (develop {δ = δ} h z)
develop {δ = δ} h (app r@star z) = app (develop {δ = δ} h r) (develop {δ = δ} h z)
develop {δ = δ} h (app r@unit z) = app (develop {δ = δ} h r) (develop {δ = δ} h z)
develop {δ = δ} h (app r@(level n) z) = app (develop {δ = δ} h r) (develop {δ = δ} h z)
develop {δ = δ} h (app r@(global n) z) = app (develop {δ = δ} h r) (develop {δ = δ} h z)
develop {δ = δ} h (app r@(app p q) z) = app (develop {δ = δ} h r) (develop {δ = δ} h z)
develop {δ = δ} h (app r@(pi p q) z) = app (develop {δ = δ} h r) (develop {δ = δ} h z)
develop {δ = δ} h (app (lam p q) z) = cut (develop {δ = extend δ} h q) (develop {δ = δ} h z)
develop {δ = δ} h (app r@(sigma p q) z) = app (develop {δ = δ} h r) (develop {δ = δ} h z)
develop {δ = δ} h (app r@(pair p q t) z) = app (develop {δ = δ} h r) (develop {δ = δ} h z)
develop {δ = δ} h (app r@(fst p) z) = app (develop {δ = δ} h r) (develop {δ = δ} h z)
develop {δ = δ} h (app r@(snd p) z) = app (develop {δ = δ} h r) (develop {δ = δ} h z)
develop {i = i} {M = M} {δ = δ} h (app {b = b} (head {T = T} m e p) z)
  rewrite double {M = M} {i = i} {δ = δ} h p | first-cut i T (dev b) =
  half m e p (develop {δ = δ} h z)
develop {i = i} {M = M} {δ = δ} h (app {b = b} (half {T = T} {u = u} m e p q) z)
  rewrite single {M = M} {i = i} {δ = δ} h p u | second-cut i T (dev u) (dev b) =
  full m e p (develop {δ = δ} h q) (develop {δ = δ} h z)
develop {i = i} {δ = δ} h (app {b = b} r@(full {u = u} {v = v} m e p q t) z)
  = cast (applied-dev {i = i} {u} {v} {b} (root p))
    (app (develop {δ = δ} h r) (develop {δ = δ} h z))
develop {δ = δ} h (pi p q) = pi (develop {δ = δ} h p) (develop {δ = extend δ} h q)
develop {δ = δ} h (lam p q) = lam (develop {δ = δ} h p) (develop {δ = extend δ} h q)
develop {δ = δ} h (sigma p q) = sigma (develop {δ = δ} h p) (develop {δ = extend δ} h q)
develop {δ = δ} h (pair p q t) = pair (develop {δ = δ} h p) (develop {δ = δ} h q) (develop {δ = δ} h t)
develop {δ = δ} h (fst p) = fst-dev {δ = δ} h p (develop {δ = δ} h p)
develop {δ = δ} h (snd p) = snd-dev {δ = δ} h p (develop {δ = δ} h p)
develop {i = i} {M = M} {δ = δ} h (head m e p)
  rewrite double {M = M} {i = i} {δ = δ} h p = head m e p
develop {i = i} {M = M} {δ = δ} h (half {u = u} m e p q)
  rewrite single {M = M} {i = i} {δ = δ} h p u = half m e p (develop {δ = δ} h q)
develop {i = i} {δ = δ} h (full {u = u} {v = v} m e p q t)
  rewrite dev-fill {α = δ} i h p u v = full m e p (develop {δ = δ} h q) (develop {δ = δ} h t)

iterate : ∀ {δ : V → Nat} → (∀ x → α x ≡ δ (i x)) →
          ∀ n → Rel α M i a b → Rel α M i (many n a) (many n b)
iterate h zero p = p
iterate {δ = δ} h (suc n) p = iterate {δ = δ} h n (develop {δ = δ} h p)
