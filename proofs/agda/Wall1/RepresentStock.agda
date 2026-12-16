{-# OPTIONS --safe --without-K #-}

module Wall1.RepresentStock where

open import Agda.Builtin.Equality using (_≡_; refl)
open import LawV2.GenericSubstitutionNaturality
open import Wall1.ProjectStep
open import Wall1.ProjectOld using (embed)
open import Wall1.ProjectSub using (along)
open import Wall1.ProjectLocal using (plug)
open import Wall1.CoverDevelopment using (dev-ren)
open import Wall1.SpecializeDiamond using (dev)
import Wall1.ConsumerSyntax as K
import Wall1.SpecializeDiamond as S
import Wall1.CompositionSyntax as C
import Wall1.TransportJoin as J

private variable
  V : Set
  a b x : KTm V

-- A stock development dominates one stock contraction and is
-- itself reachable using only the old syntax rules.
dominates : K.Step K.stock a b → K.Steps K.plus-compute b (dev a)
dominates p = J.sequential (S.triangle (S.embed p))

develops : (a : KTm V) → K.Steps K.plus-compute a (dev a)
develops a = J.sequential (S.triangle (S.stay a))

private
  stock : K.Step K.stock a b → Steps (dev a) (dev b)
  stock p = embed (J.sequential (S.triangle (S.triangle (S.embed p))))

  -- Development chooses a contraction by inspecting the original
  -- head. We need both views since a step can expose a new head.
  data App {V : Set} : KTm V → Set where
    active : ∀ {A t} → App (k-lam A t)
    passive : ∀ {f} → (∀ x → dev (k-app f x) ≡ k-app (dev f) (dev x)) → App f

  app : (f : KTm V) → App f
  app (k-sort _) = passive (λ _ → refl)
  app (k-var _) = passive (λ _ → refl)
  app (k-global _) = passive (λ _ → refl)
  app k-unit-ty = passive (λ _ → refl)
  app k-unit = passive (λ _ → refl)
  app (k-pi _ _) = passive (λ _ → refl)
  app (k-sigma _ _) = passive (λ _ → refl)
  app (k-lam _ _) = active
  app (k-app _ _) = passive (λ _ → refl)
  app (k-pair _ _ _) = passive (λ _ → refl)
  app (k-fst _) = passive (λ _ → refl)
  app (k-snd _) = passive (λ _ → refl)

  data Pair {V : Set} : KTm V → Set where
    active : ∀ {A x y} → Pair (k-pair A x y)
    passive : ∀ {p} → dev (k-fst p) ≡ k-fst (dev p) →
              dev (k-snd p) ≡ k-snd (dev p) → Pair p

  pair : (p : KTm V) → Pair p
  pair (k-sort _) = passive refl refl
  pair (k-var _) = passive refl refl
  pair (k-global _) = passive refl refl
  pair k-unit-ty = passive refl refl
  pair k-unit = passive refl refl
  pair (k-pi _ _) = passive refl refl
  pair (k-sigma _ _) = passive refl refl
  pair (k-lam _ _) = passive refl refl
  pair (k-app _ _) = passive refl refl
  pair (k-pair _ _ _) = active
  pair (k-fst _) = passive refl refl
  pair (k-snd _) = passive refl refl

  finish-app : ∀ (f x : KTm V) → Steps (k-app (dev f) (dev x)) (dev (k-app f x))
  finish-app f x with app f
  ... | passive h rewrite h x = done
  ... | active {t = t} rewrite S.bridge (dev t) (dev x) = once beta

  finish-first : (p : KTm V) → Steps (k-fst (dev p)) (dev (k-fst p))
  finish-first p with pair p
  ... | passive e _ rewrite e = done
  ... | active = once fstβ

  finish-second : (p : KTm V) → Steps (k-snd (dev p)) (dev (k-snd p))
  finish-second p with pair p
  ... | passive _ e rewrite e = done
  ... | active = once sndβ

-- Stock development commutes forward across every extended step.
-- Beta can duplicate or erase a non-stock argument. A read keeps
-- both index copies and all three carrier copies synchronized.
forward-step : Step a b → Steps (dev a) (dev b)
forward-step {a = a} beta = stock {a = a} K.beta
forward-step {a = a} fstβ = stock {a = a} K.fstβ
forward-step {a = a} sndβ = stock {a = a} K.sndβ
forward-step compute = once compute
forward-step reset = once reset
forward-step (read {A}) rewrite dev-ren free A = once read
forward-step (lam₁ p) = inside lam₁ (forward-step p)
forward-step (lam₂ p) = inside lam₂ (forward-step p)
forward-step (pi₁ p) = inside pi₁ (forward-step p)
forward-step (pi₂ p) = inside pi₂ (forward-step p)
forward-step (sum₁ p) = inside sum₁ (forward-step p)
forward-step (sum₂ p) = inside sum₂ (forward-step p)
forward-step (pair₀ p) = inside pair₀ (forward-step p)
forward-step (pair₁ p) = inside pair₁ (forward-step p)
forward-step (pair₂ p) = inside pair₂ (forward-step p)
forward-step (ap₁ {f} {g} {x} p) with app f
... | passive e rewrite e x = append (inside ap₁ (forward-step p)) (finish-app g x)
... | active with p
...   | lam₁ q = done
...   | lam₂ q = along (C.one (dev x)) (forward-step q)
forward-step (ap₂ {f} {x} {y} p) with app f
... | passive e rewrite e x | e y = inside ap₂ (forward-step p)
... | active {t = t} =
  plug {σ = C.one (dev x)} {τ = C.one (dev y)}
    (λ { bound → forward-step p ; (free i) → done }) (dev t)
forward-step (pr₁ {a} {b} p) with pair a
... | passive e _ rewrite e = append (inside pr₁ (forward-step p)) (finish-first b)
... | active with p
...   | pair₀ q = done
...   | pair₁ q = forward-step q
...   | pair₂ q = done
forward-step (pr₂ {a} {b} p) with pair a
... | passive _ e rewrite e = append (inside pr₂ (forward-step p)) (finish-second b)
... | active with p
...   | pair₀ q = done
...   | pair₁ q = done
...   | pair₂ q = forward-step q
