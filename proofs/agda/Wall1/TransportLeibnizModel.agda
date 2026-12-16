{-# OPTIONS --safe --without-K #-}

module Wall1.TransportLeibnizModel where

-- Semantic tests. The Unit section returns its method. Both the
-- inner and outer computation witnesses use one and the same schema
-- at every method. Nothing here overrides a native proof body.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Unit using (⊤; tt)
open import Agda.Builtin.Nat using (Nat)
open import LawV2.SelfContainmentGenerativity
  using (⊥; ¬_; ⊥-elim; sym; trans; cong; Fin; fzero; fsuc; fzero≠fsuc;
         fin-zero-elim; Iso; iso; _⊎_; inl; inr)
open Iso
open import Wall1.DependentReplay using (Run; extract; Natural)
open import Wall1.TransportLeibniz using (module Graph)
open import Wall1.ActionBare as A using (twist; first; last)

-- Unconditional counterexample over all coded finite predicates.
-- In particular the method and every predicate fibre may be chosen
-- with arbitrary finite cardinality. No identity test is needed.
module Finite where
  use : (P : Fin 1 → Nat) → Fin (P fzero) → (z : Fin 1) → Fin (P z)
  use P v fzero = v

  Eq : {X : Set} → X → X → Set
  Eq {X} a b = (D : X → Nat) → Fin (D a) → Fin (D b)

  β : (P : Fin 1 → Nat) (v : Fin (P fzero)) → Eq (use P v fzero) v
  β P v D = twist (D v)

  -- The action is invertible, respects all invertible recodings, and
  -- commutes with substitution of the ambient parameters.
  cancel : ∀ P v D d → β P v D (β P v D d) ≡ d
  cancel P v D = A.involutive (D v)

  recode : ∀ P v D P′ v′ D′ (e : Iso (Fin (D v)) (Fin (D′ v′))) d →
           to e (β P v D d) ≡ β P′ v′ D′ (to e d)
  recode P v D P′ v′ D′ e d = A.equivariant e d

  reindex : ∀ {Γ Δ : Set} (σ : Δ → Γ) (P : Γ → Fin 1 → Nat)
            (v : (γ : Γ) → Fin (P γ fzero)) (D : (γ : Γ) → Fin (P γ fzero) → Nat)
            (d : (γ : Γ) → Fin (D γ (v γ))) (δ : Δ) →
            (λ γ → β (P γ) (v γ) (D γ) (d γ)) (σ δ)
             ≡ β (P (σ δ)) (v (σ δ)) (D (σ δ)) (d (σ δ))
  reindex σ P v D d δ = refl

  -- Use the one-element carrier for the inner step. Its actual
  -- transport on a two-element fibre interchanges the methods.
  inner : Eq {Fin 1} fzero fzero
  inner = β (λ _ → 1) fzero

  τ : Fin 2 → Fin 2
  τ = inner (λ _ → 2)

  outer : Eq first first
  outer = β (λ _ → 2) first

  Clients : Fin 2 → Set
  Clients m = (D : Fin 1 → Fin 2 → Nat) → Fin (D fzero m) → Fin (D fzero first)

  along : Clients first
  along D d = outer (D fzero) (inner (λ z → D z first) d)

  fails : Eq (τ first) first → ⊥
  fails = A.no-finite-transport

  accidental : Eq (τ last) first
  accidental D d = d

  separates : Clients last → ⊥
  separates c = A.no-finite-transport (λ D → c (λ _ → D))

-- Unit at the full semantic size. A proof that all bare witnesses
-- pass would force every universe-wide polymorphic endomap to be
-- pointwise the identity. Conversely that principle suffices on Unit.
Head : Set₁
Head = (X : Set) → X → X

use : (P : ⊤ → Set) → P tt → ∀ z → P z
use P v tt = v

module Response (h : Head) where
  β : (P : ⊤ → Set) (v : P tt) → Run (use P v tt) v
  β P v D = h (D v)

  inner : Run tt tt
  inner = β (λ _ → ⊤) tt

  binary : ⊤ → Set
  binary _ = Fin 2

  module G = Graph inner binary (use binary first) (β binary first)

  given : G.Clients first
  given = G.along

  independent : G.Clients last → ⊥
  independent c = A.no-EqL (G.read last c)

  fails : h (Fin 2) first ≡ last → G.Actual.Observed first → ⊥
  fails p q = fzero≠fsuc (trans (sym (extract q)) p)

  obstruction : h (Fin 2) first ≡ last → Natural inner → ⊥
  obstruction p n = fzero≠fsuc (trans
    (sym (n binary binary (λ _ _ → first) first)) p)

-- Even genuine identity action leaves an independently chosen method
-- to be compared, as seen by Response.independent.
module Coherent = Response (λ _ d → d)

coherent : Natural Coherent.inner
coherent _ _ _ _ = refl

AllPass : Set₁
AllPass = (e : Run tt tt) (P : ⊤ → Set) (v : P tt) → Run (e P (use P v tt)) v

Parametric : Set₁
Parametric = (h : Head) (X : Set) (a : X) → h X a ≡ a

forces : AllPass → Parametric
forces pass h X a = extract (pass (Response.inner h) (λ _ → X) a)

suffices : Parametric → AllPass
suffices p e P v = R.by-path (p (λ X → e (λ _ → X)) (P tt) v)
  where import Wall1.DependentReplay as R

-- CONDITIONAL full-size separator. A classifier supplies an actual
-- enumeration of each two-element carrier and a refutation otherwise.
-- This extra assumption is not built from the original interface.
Classifier : Set₁
Classifier = (X : Set) → Iso X (Fin 2) ⊎ ¬ (Iso X (Fin 2))

module WithClassifier (classify : Classifier) where
  act : Head
  act X a with classify X
  ... | inl e = A.present e a
  ... | inr _ = a

  private
    standard : Iso (Fin 2) (Fin 2)
    standard = iso (λ a → a) (λ a → a) (λ a → refl) (λ a → refl)

    invert : ∀ {X Y} → Iso X Y → Iso Y X
    invert e = iso (from e) (to e) (from-to e) (to-from e)

    after : ∀ {X Y} → Iso Y (Fin 2) → Iso X Y → Iso X (Fin 2)
    after f e = iso (λ x → to f (to e x)) (λ b → from e (from f b))
      (λ b → trans (cong (to f) (to-from e (from f b))) (to-from f b))
      (λ x → trans (cong (from e) (from-to f (to e x))) (from-to e x))

  equivariant : ∀ {X Y} (e : Iso X Y) a → to e (act X a) ≡ act Y (to e a)
  equivariant {X} {Y} e a with classify X | classify Y
  ... | inl f | inl g = trans (cong (to e) (A.independent f (after g e) a))
    (to-from e (A.present g (to e a)))
  ... | inl f | inr no = ⊥-elim (no (after f (invert e)))
  ... | inr no | inl g = ⊥-elim (no (after g e))
  ... | inr _ | inr _ = refl

  involutive : (X : Set) (a : X) → act X (act X a) ≡ a
  involutive X a with classify X
  ... | inl e = trans (cong (λ b → from e (twist 2 b)) (to-from e (twist 2 (to e a))))
    (trans (cong (from e) (A.involutive 2 (to e a))) (from-to e a))
  ... | inr _ = refl

  moves : act (Fin 2) first ≡ last
  moves with classify (Fin 2)
  ... | inl e = A.independent e standard first
  ... | inr no = ⊥-elim (no standard)

  module Counter = Response act

  failure : Counter.G.Actual.Observed first → ⊥
  failure = Counter.fails moves

  no-automatic-test : AllPass → ⊥
  no-automatic-test all = failure (all Counter.inner Counter.binary first)
