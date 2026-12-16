{-# OPTIONS --safe --without-K #-}

module Wall1.FunIndexBackendClients where

-- An external observer can compare classes of open terms. A single
-- object-language decoder must work after every common substitution.
-- This argument allows references to all the open names, including
-- the index, unlimited copying, and any number of varying parameters.
open import Agda.Builtin.Equality using (_≡_; refl)
open import LawV2.GenericSubstitutionNaturality
open import Wall1.TransportJoin using (_≈_; same; via; back)
open import Wall1.TransportCongruence using (apps; ren; by-eq; move; respect)
open import Wall1.CompositionSyntax using (cut; one)
import Wall1.ConsumerSyntax as K

private variable
  V W T : Set
  f g : Sub V W
  σ : Sub W T
  a b u v : KTm W

Agree : Sub V W → Sub V W → Set
Agree f g = ∀ x → f x ≈ g x

lift : Agree f g → Agree (lift-sub f) (lift-sub g)
lift h bound = same
lift h (free x) = ren free (h x)

sub : Agree f g → ∀ t → subst f t ≈ subst g t
sub h (k-var x) = h x
sub h (k-sort n) = same
sub h k-unit = same
sub h k-unit-ty = same
sub h (k-global n) = same
sub h (k-app a b) = apps (sub h a) (sub h b)
sub h (k-pi A b) = via (respect K.pi₁ (sub h A)) (respect K.pi₂ (sub (lift h) b))
sub h (k-lam A b) = via (respect K.lam₁ (sub h A)) (respect K.lam₂ (sub (lift h) b))
sub h (k-sigma A b) = via (respect K.sum₁ (sub h A)) (respect K.sum₂ (sub (lift h) b))
sub h (k-pair T a b) = via (respect K.pair₀ (sub h T))
  (via (respect K.pair₁ (sub h a)) (respect K.pair₂ (sub h b)))
sub h (k-fst p) = respect K.pr₁ (sub h p)
sub h (k-snd p) = respect K.pr₂ (sub h p)

-- Equality after the same specialization on every slot is equivalent
-- to equality after that specialization on every possible client.
AllClients : Sub W T → Sub V W → Sub V W → Set
AllClients σ f g = ∀ t → subst σ (subst f t) ≈ subst σ (subst g t)

sufficient : Agree (σ ∘s f) (σ ∘s g) → AllClients σ f g
sufficient {σ = σ} {f = f} {g = g} h t = via (by-eq (subst-comp σ f t))
  (via (sub h t) (back (by-eq (subst-comp σ g t))))

necessary : AllClients σ f g → Agree (σ ∘s f) (σ ∘s g)
necessary h x = h (k-var x)

answers : (σ : Sub W T) (f g : Sub V W) → Agree (σ ∘s f) (σ ∘s g) →
          ∀ t → subst f t ≈ u → subst g t ≈ v → subst σ u ≈ subst σ v
answers σ f g h t p q = via (back (move σ p))
  (via (sufficient {σ = σ} {f = f} {g = g} h t) (move σ q))

-- A single hole may also be used under binders or in type annotations.
context : (σ : Sub W T) → subst σ a ≈ subst σ b →
          ∀ t → cut a t ≈ u → cut b t ≈ v → subst σ u ≈ subst σ v
context {a = a} {b = b} σ h = answers σ (one a) (one b)
  (λ { bound → h ; (free x) → same })
