{-# OPTIONS --safe --without-K #-}

module Wall1.FunIndexClosedHead where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import LawV2.GenericSubstitutionNaturality
open import Wall1.TransportJoin using (_≈_; join; via; same; forward; back)
open import Wall1.TransportCongruence using (move; apps; by-eq)
import Wall1.ConsumerSyntax as K
import Wall1.CompositionSyntax as C

private variable
  V W : Set
  t u : KTm V
  A B : KTm V
  D E : KTm (Lift V)

open import Wall1.SpecializeDiamond using (bridge)

beta : k-app (k-lam A D) t ≈ C.cut t D
beta {D = D} {t = t} rewrite bridge D t = forward (K.more K.beta K.done)

-- Computation in any argument position, including underneath binders,
-- follows by forming and contracting two beta redexes.
plug : t ≈ u → D ≈ E → C.cut t D ≈ C.cut u E
plug {t = t} {u = u} {D = D} {E = E} a d =
  via (back (beta {A = k-unit-ty} {D = D} {t = t}))
    (via (apps same a) (via beta (move (C.one u) d)))

-- A term may start with an arbitrary redex. A type already exposing
-- one of these four heads keeps the same head along reductions.
data Form : Set where
  unit data′ arr prod : Form

data Head {V : Set} : Form → KTm V → Set where
  point : Head unit k-unit-ty
  fam : ∀ {P a} → Head data′ (k-app (k-var P) a)
  fn : ∀ {A B} → Head arr (k-pi A B)
  pair : ∀ {A B} → Head prod (k-sigma A B)

private
  keep : ∀ {i} → Head i t → K.Step K.plus-compute t u → Head i u
  keep point ()
  keep fam (K.ap₁ ())
  keep fam (K.ap₂ _) = fam
  keep fn (K.pi₁ _) = fn
  keep fn (K.pi₂ _) = fn
  keep pair (K.sum₁ _) = pair
  keep pair (K.sum₂ _) = pair

  keeps : ∀ {i} → Head i t → K.Steps K.plus-compute t u → Head i u
  keeps h K.done = h
  keeps h (K.more p ps) = keeps (keep h p) ps

  exact : ∀ {i j} → Head i t → Head j t → i ≡ j
  exact point point = refl
  exact fam fam = refl
  exact fn fn = refl
  exact pair pair = refl

disjoint : ∀ {i j} → Head i t → Head j u → t ≈ u → i ≡ j
disjoint h k (join _ p q) = exact (keeps h p) (keeps k q)

-- The two components of each surviving dependent type constructor
-- can be recovered separately, still under the original binder.
private
  pi-trace : K.Steps K.plus-compute (k-pi A D) t →
    Σ _ (λ B → Σ _ (λ E → Σ (t ≡ k-pi B E) (λ _ →
       Σ (K.Steps K.plus-compute A B) (λ _ → K.Steps K.plus-compute D E))))
  pi-trace K.done = _ , _ , refl , K.done , K.done
  pi-trace (K.more (K.pi₁ p) ps) with pi-trace ps
  ... | _ , _ , e , a , b = _ , _ , e , K.more p a , b
  pi-trace (K.more (K.pi₂ p) ps) with pi-trace ps
  ... | _ , _ , e , a , b = _ , _ , e , a , K.more p b

  sig-trace : K.Steps K.plus-compute (k-sigma A D) t →
    Σ _ (λ B → Σ _ (λ E → Σ (t ≡ k-sigma B E) (λ _ →
       Σ (K.Steps K.plus-compute A B) (λ _ → K.Steps K.plus-compute D E))))
  sig-trace K.done = _ , _ , refl , K.done , K.done
  sig-trace (K.more (K.sum₁ p) ps) with sig-trace ps
  ... | _ , _ , e , a , b = _ , _ , e , K.more p a , b
  sig-trace (K.more (K.sum₂ p) ps) with sig-trace ps
  ... | _ , _ , e , a , b = _ , _ , e , a , K.more p b

parts : k-pi A D ≈ k-pi B E → Σ (A ≈ B) (λ _ → D ≈ E)
parts (join _ p q) with pi-trace p | pi-trace q
... | C , F , refl , a , b | .C , .F , refl , c , d = join C a c , join F b d

sides : k-sigma A D ≈ k-sigma B E → Σ (A ≈ B) (λ _ → D ≈ E)
sides (join _ p q) with sig-trace p | sig-trace q
... | C , F , refl , a , b | .C , .F , refl , c , d = join C a c , join F b d
