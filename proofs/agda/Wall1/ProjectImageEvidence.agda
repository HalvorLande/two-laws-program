{-# OPTIONS --safe --without-K #-}

module Wall1.ProjectImageEvidence where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.GenericSubstitutionNaturality
open import LawV2.SelfContainmentGenerativity using (_⊎_; inl; inr)
open import Wall1.ReflectBackend using (_×_)
open import Wall1.FunIndexBackend using (C; C-map; C-point; C-exact; C-agree)
open import Wall1.TransportJoin using (_≈_; same; via; back; forward; unique)
open import Wall1.TransportCongruence using (move; apps; ren; by-eq; respect; to-normal)
open import Wall1.FunIndexBackendClients using (Agree; sub)
open import Wall1.ConsumerSyntax using (Empty)
import Wall1.ConsumerSyntax as K
open import Wall1.ProjectImage

open import Wall1.ProjectImageObservers using (Output; Syntax; module Classify)

-- A supplementary record can see the original four parameters
-- before packaging. It is required to move along substitutions.
-- Its generic value g determines its value at every instance.
module Cost (O : Output) where
  open Output O
  module F = Classify O
  private variable
    V W : Set
    a b : Image V

  Saves : Y Key → Set₁
  Saves g = ∀ {V} (a b : Image V) → a ≃ b → map (fill a) g ∼ map (fill b) g →
            right a ≈ right b

  key : KTm V → KTm V → KTm V → Sub Key V
  key A x y = fill (packet A k-unit x y)

  AtPoint : Y Key → Set₁
  AtPoint g = ∀ {V} (A x y v : KTm V) → map (key A x y) g ∼ map (key A x v) g → y ≈ v

  necessary : ∀ g → Saves g → AtPoint g
  necessary g h A x y v = h (packet A k-unit x y) (packet A k-unit x v)
    (same , same , C-agree (same , inl same))

  private
    left-row : ∀ (a : Image V) → index a ≈ k-unit →
               Agree (key (carrier a) (left a) (right a)) (fill a)
    left-row a _ A₀ = same
    left-row a h r₀ = back h
    left-row a _ x₀ = same
    left-row a _ y₀ = same

    right-row : ∀ (a b : Image V) → carrier a ≈ carrier b → index b ≈ k-unit →
                left a ≈ left b → Agree (fill b) (key (carrier a) (left a) (right b))
    right-row a b h _ _ A₀ = back h
    right-row a b _ h _ r₀ = h
    right-row a b _ _ e x₀ = back e
    right-row a b _ _ _ y₀ = same

    recover : ∀ g → AtPoint g → (a b : Image V) → a ≃ b →
              map (fill a) g ∼ map (fill b) g →
              (left a ≈ left b) × ((index a ≈ k-unit) ⊎ (right a ≈ right b)) →
              right a ≈ right b
    recover g h a b _ _ (_ , inr q) = q
    recover g h a b (d , e , _) p (k , inl u) =
      h (carrier a) (left a) (right a) (right b)
        (chain (pointwise (left-row a u) g)
          (chain p (pointwise (right-row a b d (via (back e) u) k) g)))

  sufficient : ∀ g → AtPoint g → Saves g
  sufficient g h a b e p = recover g h a b e p (read {a = a} {b = b} e)

  -- No supplementary record which is itself obtainable as a
  -- natural observation of the packet can repair that loss.
  incompatible : ∀ g → F.Admissible g → Saves g → Empty
  incompatible g h p = distinct (necessary g p (k-var A₀) (k-var x₀) (k-var y₀) (k-var x₀)
    (chain (pointwise {σ = key (k-var A₀) (k-var x₀) (k-var y₀)} {close}
      (λ { A₀ → same ; r₀ → same ; x₀ → same ; y₀ → same }) g)
      (chain h (pointwise {σ = pin} {key (k-var A₀) (k-var x₀) (k-var x₀)}
        (λ { A₀ → same ; r₀ → same ; x₀ → same ; y₀ → same }) g))))
    where
    distinct : k-var y₀ ≈ k-var x₀ → Empty
    distinct q with unique (λ ()) (λ ()) q
    ... | ()

  -- Sharp cost for arbitrary raw data. At A = Unit, x = point,
  -- the side record must contain a natural copy of all term
  -- classes. Conversely any such embedding supplies a record.
  record Embeds : Set₁ where
    field
      send : ∀ {V} → KTm V → Y V
      respects : ∀ {V} {x y : KTm V} → x ≈ y → send x ∼ send y
      reflects : ∀ {V} (x y : KTm V) → send x ∼ send y → x ≈ y
      stable : ∀ {V W} (σ : Sub V W) t → map σ (send t) ∼ send (subst σ t)
  open Embeds

  encode : KTm V → Sub Key V
  encode t = key k-unit-ty k-unit t

  lower : ∀ g → Saves g → Embeds
  send (lower g p) x = map (encode x) g
  respects (lower g p) {x = x} {y} e = pointwise {σ = encode x} {encode y}
    (λ { A₀ → same ; r₀ → same ; x₀ → same ; y₀ → e }) g
  reflects (lower g p) x y = necessary g p k-unit-ty k-unit x y
  stable (lower g p) σ t = chain (comp-law σ (encode t) g)
    (pointwise {σ = σ ∘s encode t} {encode (subst σ t)}
      (λ { A₀ → same ; r₀ → same ; x₀ → same ; y₀ → same }) g)

  upper : ∀ e → Saves (send e (k-var y₀))
  upper e a b q h = reflects e (right a) (right b) (chain
    (rev (stable e (fill a) (k-var y₀))) (chain h (stable e (fill b) (k-var y₀))))

-- The independent second letter itself reaches this cost.
save-right : Cost.Saves Syntax (k-var y₀)
save-right a b _ h = h
