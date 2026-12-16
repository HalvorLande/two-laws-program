{-# OPTIONS --safe --without-K #-}

module Wall1.ProjectOld where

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

open import Wall1.ReflectBackend using (_×_)
import Wall1.TransportJoin as J

-- Freshness is explicit. Other positive globals stay opaque.
Old : KTm V → Set
Old (k-global 0) = ⊤
Old (k-global 1) = Empty
Old (k-global (suc (suc _))) = ⊤
Old (k-var _) = ⊤
Old (k-sort _) = ⊤
Old k-unit = ⊤
Old k-unit-ty = ⊤
Old (k-app a b) = Old a × Old b
Old (k-lam a b) = Old a × Old b
Old (k-pi a b) = Old a × Old b
Old (k-sigma a b) = Old a × Old b
Old (k-pair T a b) = Old T × Old a × Old b
Old (k-fst a) = Old a
Old (k-snd a) = Old a

weaken : (ρ : V → W) (t : KTm V) → Old t → Old (rename ρ t)
weaken ρ (k-global 0) h = h
weaken ρ (k-global 1) h = h
weaken ρ (k-global (suc (suc n))) h = h
weaken ρ (k-var _) h = h
weaken ρ (k-sort _) h = h
weaken ρ k-unit h = h
weaken ρ k-unit-ty h = h
weaken ρ (k-app a b) (p , q) = weaken ρ a p , weaken ρ b q
weaken ρ (k-lam a b) (p , q) = weaken ρ a p , weaken (lift-ren ρ) b q
weaken ρ (k-pi a b) (p , q) = weaken ρ a p , weaken (lift-ren ρ) b q
weaken ρ (k-sigma a b) (p , q) = weaken ρ a p , weaken (lift-ren ρ) b q
weaken ρ (k-pair T a b) (h , p , q) = weaken ρ T h , weaken ρ a p , weaken ρ b q
weaken ρ (k-fst a) h = weaken ρ a h
weaken ρ (k-snd a) h = weaken ρ a h

lift : (σ : Sub V W) → (∀ i → Old (σ i)) → ∀ i → Old (lift-sub σ i)
lift σ h bound = tt
lift σ h (free i) = weaken free (σ i) (h i)

sub : (σ : Sub V W) → (∀ i → Old (σ i)) → (t : KTm V) → Old t → Old (subst σ t)
sub σ h (k-global 0) p = p
sub σ h (k-global 1) p = p
sub σ h (k-global (suc (suc n))) p = p
sub σ h (k-var i) p = h i
sub σ h (k-sort _) p = p
sub σ h k-unit p = p
sub σ h k-unit-ty p = p
sub σ h (k-app a b) (p , q) = sub σ h a p , sub σ h b q
sub σ h (k-lam a b) (p , q) = sub σ h a p , sub (lift-sub σ) (lift σ h) b q
sub σ h (k-pi a b) (p , q) = sub σ h a p , sub (lift-sub σ) (lift σ h) b q
sub σ h (k-sigma a b) (p , q) = sub σ h a p , sub (lift-sub σ) (lift σ h) b q
sub σ h (k-pair T a b) (r , p , q) = sub σ h T r , sub σ h a p , sub σ h b q
sub σ h (k-fst a) p = sub σ h a p
sub σ h (k-snd a) p = sub σ h a p

plain : Step t u → Old t → K.Step K.plus-compute t u × Old u
plain (beta {b = b} {a}) ((_ , p) , q) =
  K.beta , sub (K.one a) (λ { bound → q ; (free i) → tt }) b p
plain fstβ (_ , p , _) = K.fstβ , p
plain sndβ (_ , _ , q) = K.sndβ , q
plain compute ((_ , p) , _) = K.compute refl , p
plain reset ((() , _) , _)
plain read ((() , _) , _)
plain (ap₁ e) (p , q) with plain e p
... | k , w = K.ap₁ k , (w , q)
plain (ap₂ e) (q , p) with plain e p
... | k , w = K.ap₂ k , (q , w)
plain (lam₁ e) (p , q) with plain e p
... | k , w = K.lam₁ k , (w , q)
plain (lam₂ e) (q , p) with plain e p
... | k , w = K.lam₂ k , (q , w)
plain (pi₁ e) (p , q) with plain e p
... | k , w = K.pi₁ k , (w , q)
plain (pi₂ e) (q , p) with plain e p
... | k , w = K.pi₂ k , (q , w)
plain (sum₁ e) (p , q) with plain e p
... | k , w = K.sum₁ k , (w , q)
plain (sum₂ e) (q , p) with plain e p
... | k , w = K.sum₂ k , (q , w)
plain (pair₀ e) (p , q , r) with plain e p
... | k , w = K.pair₀ k , (w , q , r)
plain (pair₁ e) (q , p , r) with plain e p
... | k , w = K.pair₁ k , (q , w , r)
plain (pair₂ e) (q , r , p) with plain e p
... | k , w = K.pair₂ k , (q , r , w)
plain (pr₁ e) p with plain e p
... | k , w = K.pr₁ k , w
plain (pr₂ e) p with plain e p
... | k , w = K.pr₂ k , w

sequence : Steps t u → Old t → K.Steps K.plus-compute t u
sequence done h = K.done
sequence (more p ps) h with plain p h
... | e , k = K.more e (sequence ps k)

include : K.Step K.plus-compute a b → Step a b
include K.beta = beta
include K.fstβ = fstβ
include K.sndβ = sndβ
include (K.compute refl) = compute
include (K.ap₁ e) = ap₁ (include e)
include (K.ap₂ e) = ap₂ (include e)
include (K.lam₁ e) = lam₁ (include e)
include (K.lam₂ e) = lam₂ (include e)
include (K.pi₁ e) = pi₁ (include e)
include (K.pi₂ e) = pi₂ (include e)
include (K.sum₁ e) = sum₁ (include e)
include (K.sum₂ e) = sum₂ (include e)
include (K.pair₀ e) = pair₀ (include e)
include (K.pair₁ e) = pair₁ (include e)
include (K.pair₂ e) = pair₂ (include e)
include (K.pr₁ e) = pr₁ (include e)
include (K.pr₂ e) = pr₂ (include e)

embed : K.Steps K.plus-compute a b → Steps a b
embed K.done = done
embed (K.more p ps) = more (include p) (embed ps)

extend : a J.≈ b → Join a b
extend (J.join z p q) = join z (embed p) (embed q)

reflect : Old a → Old b → Join a b → a J.≈ b
reflect h k (join z p q) = J.join z (sequence p h) (sequence q k)
