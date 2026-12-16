{-# OPTIONS --safe --without-K #-}

module Wall1.TransportCongruence where

open import Agda.Builtin.Equality using (_≡_; refl)
open import LawV2.GenericSubstitutionNaturality
open import Wall1.TransportJoin
open import Wall1.ForkTree using (Tree; eval; pat; op; hole; fork; point)
open import Wall1.ForkFactor using (family)
import Wall1.TransportIndex as N
import Wall1.SpecializeDiamond as S
import Wall1.TransportParallel as U
import Wall1.ConsumerSyntax as K
import Wall1.ConsumerReplay as R
import Wall1.CompositionSyntax as C

private variable
  V W : Set
  a b c d : KTm V

by-eq : a ≡ b → a ≈ b
by-eq refl = same

respect : {f : KTm V → KTm W} →
  (∀ {a b} → K.Step K.plus-compute a b → K.Step K.plus-compute (f a) (f b)) →
  ∀ {a b} → a ≈ b → f a ≈ f b
respect h (join _ p q) = join _ (inside h p) (inside h q)

apps : a ≈ b → c ≈ d → k-app a c ≈ k-app b d
apps {b = b} {c} p q = via (respect (λ e → K.ap₁ {x = c} e) p)
                           (respect (λ e → K.ap₂ {f = b} e) q)

along : (σ : Sub V W) {a b : KTm V} → a ↠ b → subst σ a ↠ subst σ b
along σ stop = stop
along σ (step (ordinary p) q) =
  step (ordinary (S.plug (λ x → S.stay (σ x)) p)) (along σ q)
along σ (step (publicβ p) q) =
  step (publicβ (U.plug (λ x → U.stay (σ x)) p)) (along σ q)

move : (σ : Sub V W) {a b : KTm V} → a ≈ b → subst σ a ≈ subst σ b
move σ (join _ p q) = join _ (series (along σ (parallel p))) (series (along σ (parallel q)))

ren : (ρ : V → W) {a b : KTm V} → a ≈ b → rename ρ a ≈ rename ρ b
ren ρ {a} {b} e = via (by-eq (law a)) (via (move (k-var ∘ ρ) e) (by-eq (sym (law b))))
  where
  law : ∀ t → rename ρ t ≡ subst (k-var ∘ ρ) t
  law t = trans (cong (rename ρ) (sym (subst-id t))) (rename-subst-fusion ρ id-sub t)

tree : (t : Tree) → a ≈ b → eval t a ≈ eval t b
tree hole e = e
tree point e = same
tree (fork a b) e = apps (apps same (tree a e)) (tree b e)

to-normal : Normal b → a ≈ b → K.Steps K.plus-compute a b
to-normal n (join _ h k) rewrite sym (R.stays n k) = h

-- The two closed routes in the strengthened comparison. Parameter
-- types are compared by the same certified index computation.
module Routes (p m v : KTm V) (t : Tree) where
  A B : KTm V
  A = K.use (k-lam k-unit-ty (k-app (C.up p) (pat t))) m k-unit
  B = K.use p v (eval t k-unit)

  domains : k-app p (eval t k-unit) ≈ k-app p k-unit
  domains = apps same (forward (N.closed t))

  first : A ≈ m
  first = forward (K.more (K.compute refl) K.done)

  second : B ≈ v
  second = forward (append (inside K.ap₂ (N.closed t)) (K.more (K.compute refl) K.done))

  compare : m ≈ v → A ≈ B
  compare h = via first (via h (back second))

  requires : A ≈ B → m ≈ v
  requires h = via (back first) (via h second)
