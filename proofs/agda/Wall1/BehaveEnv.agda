{-# OPTIONS --safe --without-K #-}

module Wall1.BehaveEnv where

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.GenericSubstitutionNaturality
import Wall1.ConsumerSyntax as K
open import Wall1.ProjectStep
import Wall1.ProjectOld as O
open O using (Old)
import Wall1.ProjectPaths as P
import Wall1.RepresentStrip as L
import Wall1.ProjectSub as U
open import Wall1.CompositionSyntax using (here; up; cut; one; under; drop)
import Wall1.TransportJoin as J
open J using (_≈_)
import Wall1.TransportCongruence as G
open import Wall1.ReflectBackend using (_×_)
open import Wall1.BehavePoint using (Stable; Must; delay; constant)

private variable
  V W Z : Set
  a b c d f g i j r s t u v w x y z A B : KTm V

open import Wall1.BehaveRelation

-- V indexes object-language variables. W is the ambient set of
-- observable names. No reflexivity at inadmissible substitutions.
record World (V W : Set) : Set₁ where
  field
    rel : Sub V W → Sub V W → Set
    rev : ∀ {σ τ} → rel σ τ → rel τ σ
    via : ∀ {σ τ υ} → rel σ τ → rel τ υ → rel σ υ
    ext : ∀ {σ τ σ′ τ′} → σ ≗ σ′ → τ ≗ τ′ → rel σ τ → rel σ′ τ′
open World public

private variable
  I : Set
  Γ : World V W
  Δ : World Z W

left : (Γ : World V W) → ∀ {σ τ} → rel Γ σ τ → rel Γ σ σ
left Γ h = via Γ h (rev Γ h)

uniform : {V W : Set} → Rel W → World V W
rel (uniform X) σ τ = ∀ i → eq X (σ i) (τ i)
rev (uniform X) h i = flip X (h i)
via (uniform X) h k i = chain X (h i) (k i)
ext (uniform X) e d h i = both X (G.by-eq (sym (e i))) (G.by-eq (sym (d i))) (h i)

record Ty {V W : Set} (Γ : World V W) : Set₁ where
  field
    at : Sub V W → Rel W
    coe : ∀ {σ τ} → rel Γ σ τ → at σ ⊆ at τ
open Ty public

plain : (Γ : World V W) → Rel W → Ty Γ
at (plain Γ X) σ = X
coe (plain Γ X) h p = p

Judgment : {Γ : World V W} → Ty Γ → KTm V → KTm V → Set
Judgment {Γ = Γ} X t u = ∀ {σ τ} → rel Γ σ τ → eq (at X σ) (subst σ t) (subst τ u)

Maps : World V W → World Z W → Sub V Z → Set
Maps Γ Δ θ = ∀ {σ τ} → rel Δ σ τ → rel Γ (σ ∘s θ) (τ ∘s θ)

identity : Maps Γ Γ id-sub
identity h = h

compose : {Γ : World V W} {Δ : World Z W} {Ξ : World I W} {θ : Sub V Z} {δ : Sub Z I} →
          Maps Γ Δ θ → Maps Δ Ξ δ → Maps Γ Ξ (δ ∘s θ)
compose {Γ = Γ} {θ = θ} {δ} p q {σ} {τ} h =
  ext Γ (λ i → sym (subst-comp σ δ (θ i))) (λ i → sym (subst-comp τ δ (θ i))) (p (q h))

pull : {Γ : World V W} {Δ : World Z W} → (X : Ty Γ) (θ : Sub V Z) → Maps Γ Δ θ → Ty Δ
at (pull X θ m) σ = at X (σ ∘s θ)
coe (pull X θ m) h = coe X (m h)

cut-both : {Γ : World V W} {Δ : World Z W} {t u : KTm V} → (X : Ty Γ) (θ : Sub V Z) (m : Maps Γ Δ θ) →
           Judgment X t u → Judgment (pull {Δ = Δ} X θ m) (subst θ t) (subst θ u)
cut-both {t = t} {u = u} X θ m p {σ} {τ} h =
  both (at X (σ ∘s θ)) (G.by-eq (subst-comp σ θ t)) (G.by-eq (subst-comp τ θ u)) (p (m h))

tail : Sub (Lift V) W → Sub V W
tail σ i = σ (free i)

push : Sub V W → KTm W → Sub (Lift V) W
push σ x bound = x
push σ x (free i) = σ i

infixl 8 _▻_
_▻_ : (Γ : World V W) → Ty Γ → World (Lift V) W
rel (Γ ▻ X) σ τ = rel Γ (tail σ) (tail τ) × eq (at X (tail σ)) (σ bound) (τ bound)
rev (Γ ▻ X) {σ} (h , p) = rev Γ h , coe X h (flip (at X (tail σ)) p)
via (Γ ▻ X) {σ} (h , p) (k , q) =
  via Γ h k , chain (at X (tail σ)) p (coe X (rev Γ h) q)
ext (Γ ▻ X) {σ} {τ} {σ′} e d (h , p) =
  ext Γ (λ i → e (free i)) (λ i → d (free i)) h ,
  coe X {τ = tail σ′} (ext Γ (λ _ → refl) (λ i → e (free i)) (left Γ h))
    (both (at X (tail σ)) (G.by-eq (sym (e bound))) (G.by-eq (sym (d bound))) p)

wk : Sub V (Lift V)
wk = k-var ∘ free

weaken : (Γ : World V W) (X : Ty Γ) → Maps Γ (Γ ▻ X) wk
weaken Γ X (h , p) = h

variable₀ : (Γ : World V W) (X : Ty Γ) →
  Judgment (pull {Δ = Γ ▻ X} X wk (λ {σ} {τ} → weaken Γ X {σ} {τ})) here here
variable₀ Γ X (h , p) = p

single : {Γ : World V W} (X : Ty Γ) {t : KTm V} →
         Judgment X t t → Maps (Γ ▻ X) Γ (one t)
single X p h = h , p h

lift-map : {Γ : World V W} {Δ : World Z W} (X : Ty Γ) (θ : Sub V Z) (m : Maps Γ Δ θ) →
           Maps (Γ ▻ X) (Δ ▻ pull {Δ = Δ} X θ m) (lift-sub θ)
lift-map {Γ = Γ} X θ m {σ} {τ} (h , p) =
  ext Γ ea eb (m h) , coe X (ext Γ (λ _ → refl) ea (left Γ (m h))) p
  where
  ea : (tail σ ∘s θ) ≗ tail (σ ∘s lift-sub θ)
  ea i = sym (subst-rename-fusion σ free (θ i))
  eb : (tail τ ∘s θ) ≗ tail (τ ∘s lift-sub θ)
  eb i = sym (subst-rename-fusion τ free (θ i))
