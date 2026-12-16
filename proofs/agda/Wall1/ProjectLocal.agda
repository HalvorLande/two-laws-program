{-# OPTIONS --safe --without-K #-}

module Wall1.ProjectLocal where

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import LawV2.GenericSubstitutionNaturality
open import Wall1.FunIndexBackend using (C; d; F; C-map)
import Wall1.ConsumerSyntax as K
open K using (use; Empty)

open import Wall1.ProjectStep
open import Wall1.CompositionSyntax using (up; here)
import Wall1.CompositionSyntax as D
import Wall1.SpecializeDiamond as S

private variable
  V W : Set
  a b c x y t u : KTm V

open import Wall1.ProjectSub using (move; ren)
open import Wall1.ProjectPeak using (resolve; point)

Maps : Sub V W → Sub V W → Set
Maps σ τ = ∀ x → Steps (σ x) (τ x)

lifted : ∀ {σ τ : Sub V W} → Maps σ τ → Maps (lift-sub σ) (lift-sub τ)
lifted p bound = done
lifted p (free x) = inside (ren free) (p x)

plug : ∀ {σ τ : Sub V W} → Maps σ τ → ∀ a → Steps (subst σ a) (subst τ a)
plug h (k-var x) = h x
plug h (k-sort _) = done
plug h (k-global _) = done
plug h k-unit = done
plug h k-unit-ty = done
plug h (k-app f a) = append (inside ap₁ (plug h f)) (inside ap₂ (plug h a))
plug h (k-lam A t) = append (inside lam₁ (plug h A)) (inside lam₂ (plug (lifted h) t))
plug h (k-pi A t) = append (inside pi₁ (plug h A)) (inside pi₂ (plug (lifted h) t))
plug h (k-sigma A t) = append (inside sum₁ (plug h A)) (inside sum₂ (plug (lifted h) t))
plug h (k-pair T a b) = append (inside pair₀ (plug h T))
  (append (inside pair₁ (plug h a)) (inside pair₂ (plug h b)))
plug h (k-fst a) = inside pr₁ (plug h a)
plug h (k-snd a) = inside pr₂ (plug h a)

private
  fn : ∀ {A : KTm V} {t x u} → Step (k-app (k-lam A t) x) u → Join (subst (K.one x) t) u
  fn beta = same
  fn (ap₁ (lam₁ p)) = back (forward (once beta))
  fn {x = x} (ap₁ (lam₂ p)) = join _ (once (move (K.one x) p)) (once beta)
  fn {t = t} {x} (ap₂ {y = y} p) = join _
    (plug {σ = K.one x} {K.one y} (λ { bound → once p ; (free _) → done }) t) (once beta)

  first : ∀ {T : KTm V} {a b t} → Step (k-fst (k-pair T a b)) t → Join a t
  first fstβ = same
  first (pr₁ (pair₀ p)) = back (forward (once fstβ))
  first (pr₁ (pair₁ p)) = join _ (once p) (once fstβ)
  first (pr₁ (pair₂ p)) = back (forward (once fstβ))

  second : ∀ {T : KTm V} {a b t} → Step (k-snd (k-pair T a b)) t → Join b t
  second sndβ = same
  second (pr₂ (pair₀ p)) = back (forward (once sndβ))
  second (pr₂ (pair₁ p)) = back (forward (once sndβ))
  second (pr₂ (pair₂ p)) = join _ (once p) (once sndβ)

  owner : ∀ {p : KTm V} {m t} → Step (use p m k-unit) t → Join m t
  owner compute = same
  owner (ap₁ (ap₁ (ap₁ ())))
  owner (ap₁ (ap₁ (ap₂ _))) = back (forward (once compute))
  owner (ap₁ (ap₂ p)) = join _ (once p) (once compute)
  owner (ap₂ ())

  at-point : Step (R k-unit a) t → Join a t
  at-point reset = same
  at-point read = forward point
  at-point (ap₁ (ap₁ ()))
  at-point (ap₁ (ap₂ ()))
  at-point (ap₂ p) = join _ (once p) (once reset)

-- Root overlaps need only a finite valley. The two parallel
-- competitors need not close in a single step each.
local : Step a b → Step a c → Join b c
local beta q = fn q
local fstβ q = first q
local sndβ q = second q
local compute q = owner q
local reset q = at-point q
local read q = resolve q refl
local p beta = back (fn p)
local p fstβ = back (first p)
local p sndβ = back (second p)
local p compute = back (owner p)
local p reset = back (at-point p)
local p read = back (resolve p refl)
local (ap₁ p) (ap₁ q) = respect ap₁ (local p q)
local (ap₁ p) (ap₂ q) = join _ (once (ap₂ q)) (once (ap₁ p))
local (ap₂ p) (ap₁ q) = join _ (once (ap₁ q)) (once (ap₂ p))
local (ap₂ p) (ap₂ q) = respect ap₂ (local p q)
local (lam₁ p) (lam₁ q) = respect lam₁ (local p q)
local (lam₁ p) (lam₂ q) = join _ (once (lam₂ q)) (once (lam₁ p))
local (lam₂ p) (lam₁ q) = join _ (once (lam₁ q)) (once (lam₂ p))
local (lam₂ p) (lam₂ q) = respect lam₂ (local p q)
local (pi₁ p) (pi₁ q) = respect pi₁ (local p q)
local (pi₁ p) (pi₂ q) = join _ (once (pi₂ q)) (once (pi₁ p))
local (pi₂ p) (pi₁ q) = join _ (once (pi₁ q)) (once (pi₂ p))
local (pi₂ p) (pi₂ q) = respect pi₂ (local p q)
local (sum₁ p) (sum₁ q) = respect sum₁ (local p q)
local (sum₁ p) (sum₂ q) = join _ (once (sum₂ q)) (once (sum₁ p))
local (sum₂ p) (sum₁ q) = join _ (once (sum₁ q)) (once (sum₂ p))
local (sum₂ p) (sum₂ q) = respect sum₂ (local p q)
local (pair₀ p) (pair₀ q) = respect pair₀ (local p q)
local (pair₀ p) (pair₁ q) = join _ (once (pair₁ q)) (once (pair₀ p))
local (pair₀ p) (pair₂ q) = join _ (once (pair₂ q)) (once (pair₀ p))
local (pair₁ p) (pair₀ q) = join _ (once (pair₀ q)) (once (pair₁ p))
local (pair₁ p) (pair₁ q) = respect pair₁ (local p q)
local (pair₁ p) (pair₂ q) = join _ (once (pair₂ q)) (once (pair₁ p))
local (pair₂ p) (pair₀ q) = join _ (once (pair₀ q)) (once (pair₂ p))
local (pair₂ p) (pair₁ q) = join _ (once (pair₁ q)) (once (pair₂ p))
local (pair₂ p) (pair₂ q) = respect pair₂ (local p q)
local (pr₁ p) (pr₁ q) = respect pr₁ (local p q)
local (pr₂ p) (pr₂ q) = respect pr₂ (local p q)

-- Newman's argument on the actual untyped reduction relation.
confluent : SN t → Steps t u → Steps t a → Join u a
confluent h done q = forward q
confluent h p done = back (forward p)
confluent (acc h) (more p ps) (more q qs) with local p q
... | join w l r with confluent (h p) ps l | confluent (h q) r qs
... | join x f g | join y v t with confluent (h p) (append l g) (append l v)
... | join z c d = join z (append f c) (append t d)
