{-# OPTIONS --safe --without-K #-}

-- From ONE inert instance per entry to a simultaneous public map.
-- The type check is on the unspecialized backend entries. A delivered
-- result supplies only the stock equality and public shape.
module Wall1.ReflectOne where

open import Wall1.ReflectSyntax hiding (back)
open import Wall1.ReflectAssignment
open import Wall1.ReflectBackend using (Lookup; add; _×_)
open import Wall1.ReflectLayout using (Layout)
open import Wall1.ReflectFresh
import Wall1.ReflectFixed as P
import Wall1.ReflectEta as E
import Wall1.ReflectGuard as Guard
import Wall1.ReflectShape as Shape
import Wall1.ReflectSample as Sam
import Wall1.ReflectReduction as D
import Wall1.ReflectSubject as H
import Wall1.SpecializeDiamond as S
import Wall1.CompositionSyntax as C
open import Wall1.ForkLift using (to-normal)
open import LawV2.SelfContainmentGenerativity using
  (_≤_; _<_; z≤n; s≤s; ≤-refl; ⊥; ⊥-elim; ¬_; _⊎_; inl; inr)
open S using (_≈_; _↠_)

private variable V W : Set

-- The destination type of names, arities and substitution may vary
-- between samples. Earlier slots may stay neutral. The more general
-- condition allows exactly the displayed partial public spines.
record Sample (F : Frame V) (t : KTm V) : Set₁ where
  field
    Target : Set
    before : V → Nat
    after : Target → Nat
    names : Shape.Total F before
    sub : Sub V Target
    inert : P.Fixed before after sub
    observed : KTm Target
    public-shape : P.Public after 0 observed
    compared : subst sub t ≈ observed

-- No normalization of t as an input. A reduction of the observation
-- is pulled back to the open term. Subject reduction supplies the
-- typing needed for the one possible binder-annotation ambiguity.
module Recover {F : Frame V} {t : KTm V} (s : Sample F t) where
  open Sample s
  deliver : ∀ {L A} → D.Strict L t A →
    Σ Expr (λ e → Face e × (t ↠ code F e) × (subst sub (code F e) ≡ observed))
  deliver d with Sam.pull-many inert t (to-normal (P.normal public-shape) compared)
  ... | v , r , eq with Shape.readable names
      (Guard.at-typed inert (Shape.backward sub (normal-image eq))
        (D.embed (H.reduce d r)) public-shape (S.by-eq eq))
    where
    normal-image : ∀ {u} → u ≡ observed → S.Normal u
    normal-image refl = P.normal public-shape
  ...   | a , k = _ , a , cast k r , S-to-eq k eq
    where
    cast : ∀ {u v} → u ≡ v → t ↠ v → t ↠ u
    cast refl r = r
    S-to-eq : ∀ {u v} → u ≡ v → subst sub v ≡ observed → subst sub u ≡ observed
    S-to-eq refl p = p

-- Open the hidden map over its own dependent telescope. No source
-- assignment, presented body or type reflection has yet been used.
one : ∀ {L : Lookup V} {f γ As B} (F : Frame V) →
  D.Strict L f (row γ As B) →
  Sample (walk (size As) F) (E.probe (size As) f) →
  Σ Expr (Body F (size As) f)
one {As = []} F d s with Recover.deliver s d
... | e , h , r , _ = e , body h (S.forward r)
one {f = f} {γ} {A ∷ As} {B} F d s
  with one {f = k-app (C.up f) C.here} {bind γ} {As} {B} (fresh F) (H.fresh d) s
... | e , body a h = e , body a h

-- Lookup is unique, and an image can be selected by slot number even
-- in the absence of proof irrelevance or a choice principle.
private
  less : ∀ {i n} → i ≤ n → i ≤ suc n
  less z≤n = z≤n
  less (s≤s p) = s≤s (less p)

  outside : ∀ {i} → ¬ (i < i)
  outside (s≤s p) = outside p

  bound-slot : ∀ {Γ i d} → Slot Γ i d → i < length Γ
  bound-slot last = ≤-refl
  bound-slot (old s) = less (bound-slot s)

  before : ∀ {Γ i d} → Slot Γ i d → ¬ (i ≡ length Γ)
  before s refl = outside (bound-slot s)

  single : ∀ {Γ i j d e} → Slot Γ i d → Slot Γ j e → i ≡ j → d ≡ e
  single last last p = refl
  single last (old s) p = ⊥-elim (before s (sym p))
  single (old s) last p = ⊥-elim (before s p)
  single (old s) (old t) p = single s t p

  equal? : ∀ (i j : Nat) → (i ≡ j) ⊎ ¬ (i ≡ j)
  equal? zero zero = inl refl
  equal? zero (suc j) = inr (λ ())
  equal? (suc i) zero = inr (λ ())
  equal? (suc i) (suc j) with equal? i j
  ... | inl refl = inl refl
  ... | inr k = inr (λ { refl → k refl })

  find : ∀ Γ i → (Σ Decl (Slot Γ i)) ⊎ (∀ {d} → ¬ Slot Γ i d)
  find empty i = inr (λ ())
  find (Γ ▻ d) i with equal? i (length Γ)
  ... | inl refl = inl (d , last)
  ... | inr h with find Γ i
  ...   | inl (e , s) = inl (e , old s)
  ...   | inr k = inr (λ { last → h refl ; (old s) → k s })

Samples : Context → (Nat → KTm Nat) → Set₁
Samples Ξ h = ∀ {i As B} → Slot Ξ i (decl As B) →
  Sample (walk (size As) initial) (E.probe (size As) (hidden (h i)))

module Assemble {Ξ L h} (b : Backend Ξ L h) (s : Samples Ξ h) where
  pick : ∀ {i As B} → Slot Ξ i (decl As B) →
    Σ Expr (Body initial (size As) (hidden (h i)))
  pick {i} {As} {B} v = one {γ = source (hidden ∘ h) (view initial)} {As} {B}
    initial (checked b v) (s v)

  choose : ∀ i → Σ Expr (λ e → ∀ {As B} → Slot Ξ i (decl As B) →
    Body initial (size As) (hidden (h i)) e)
  choose i with find Ξ i
  ... | inr k = point , (λ v → ⊥-elim (k v))
  ... | inl (decl As B , v) with pick v
  ...   | e , w = e , (λ u → same-type (single u v refl) w)
    where
    same-type : ∀ {As′ B′} → decl As′ B′ ≡ decl As B →
      Body initial (size As) (hidden (h i)) e → Body initial (size As′) (hidden (h i)) e
    same-type refl r = r

  open import Agda.Builtin.Sigma using (fst; snd)

  images : Images
  images i = fst (choose i)

  presented : Present Ξ h images
  presented {i} = snd (choose i)

  public-map : ∀ {Γ} → Layout Γ nil initial L → MapTo basic Γ Ξ images
  public-map w = reconstruct {h = h} {σ = images} w b presented

  saturated : ∀ {e} → Sat Ξ e →
    emit (source (hidden ∘ h) (view initial)) e ≈ code initial (act images e)
  saturated = agree (exposure {Ξ} {h} {images} presented)

  canonical : ∀ {σ} → Present Ξ h σ → ∀ {i d} → Slot Ξ i d → images i ≡ σ i
  canonical q {d = decl _ _} v = unique (presented v) (q v)
