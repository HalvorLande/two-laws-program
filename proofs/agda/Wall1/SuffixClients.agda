{-# OPTIONS --safe --without-K #-}

module Wall1.SuffixClients where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Wall1.HandoffRepresentation using (Scope; sym; cong; _∙_)

-- Contexts over a fixed earlier base, in the adopted equality.
-- H determines which histories are compared. Payload p is to be
-- reproduced from surviving view s. The common point-only contract
-- is H = A = Γ.D(*), p = id, s = insertion of the point.
module Clients (C : Scope) where
  open Scope C
  private variable A T H Z Y : Obj

  record Decoder {A T H : Obj} (p : Hom H A) (s : Hom H T) : Set where
    constructor decode
    field
      read : Hom T A
      preserves : read ∘ s ≡ p
  open Decoder

  -- One extension of each old client. No postcomposition law required.
  record All {A T H : Obj} (p : Hom H A) (s : Hom H T) : Set where
    field
      use : ∀ {Z} → Hom A Z → Hom T Z
      keeps : ∀ {Z} (z : Hom A Z) → use z ∘ s ≡ z ∘ p
  open All

  module Contract {p : Hom H A} {s : Hom H T} where
    recover : All p s → Decoder p s
    recover P = decode (use P id) (keeps P id ∙ left p)

    extend : Decoder p s → All p s
    use (extend b) z = z ∘ read b
    keeps (extend b) z = assoc z (read b) s ∙ cong (z ∘_) (preserves b)

    linked : (b : Decoder p s) → ∀ (z : Hom A Z) (k : Hom Z Y) →
             use (extend b) (k ∘ z) ≡ k ∘ use (extend b) z
    linked b z k = assoc k z (read b)

    -- Conversely naturality in the old client's output forces exactly
    -- this interpretation up to the comparison adopted by the scope.
    Natural : All p s → Set
    Natural P = ∀ {Z Y} (z : Hom A Z) (k : Hom Z Y) →
                use P (k ∘ z) ≡ k ∘ use P z

    determined : (P : All p s) → Natural P → (z : Hom A Z) →
                 use P z ≡ use (extend (recover P)) z
    determined P law z = sym (cong (use P) (right z)) ∙ law id z

    -- The correct view can be used under any assignment to H,
    -- even if the old client was never registered at the generic input.
    replay : (b : Decoder p s) (z : Hom A Z) (a : Hom Y H) →
             use (extend b) z ∘ (s ∘ a) ≡ (z ∘ p) ∘ a
    replay b z a = sym (assoc (use (extend b) z) s a) ∙
                   cong (_∘ a) (keeps (extend b) z)

    collision : (b : Decoder p s) (i j : Hom Z H) → s ∘ i ≡ s ∘ j → p ∘ i ≡ p ∘ j
    collision b i j e = sym (cong (_∘ i) (preserves b)) ∙ assoc (read b) s i ∙
                         cong (read b ∘_) e ∙ sym (assoc (read b) s j) ∙
                         cong (_∘ j) (preserves b)

  retained : (p : Hom H A) → Decoder p id
  retained p = decode p (right p)

  -- Generated histories H carry an old input and the later index.
  -- j inserts the constructor into H, so p j = id and F j = i.
  -- Recovering the old input from F suffices for point extension.
  generated : (p : Hom H A) (F : Hom H T) (j : Hom A H) →
              p ∘ j ≡ id → Decoder p F → Decoder id (F ∘ j)
  generated p F j e b = decode (read b)
    (sym (assoc (read b) F j) ∙ cong (_∘ j) (preserves b) ∙ e)

  -- If the surviving view ignores a genuinely independent slot in
  -- a joint record, recovering it for every history collapses that slot.
  independent : (p : Hom H A) (s : Hom H T) → Decoder p s →
                (put : Hom Z A → Hom Z H) →
                (∀ a → p ∘ put a ≡ a) → (∀ a b → s ∘ put a ≡ s ∘ put b) →
                (a b : Hom Z A) → a ≡ b
  independent p s k put stored hidden a b = sym (stored a) ∙
    Contract.collision k (put a) (put b) (hidden a b) ∙ stored b

-- Only the listed small codes may serve as motives. U, D and the
-- contextual programs here are parameters in the metatheory.
module Lift (U : Set) (o : U) (Code : Set) (El : Code → Set)
            (r : (P : U → Code) → El (P o) → (x : U) → El (P x))
            (compute : (P : U → Code) (b : El (P o)) → r P b o ≡ b)
            (D : U → Code) where
  V : U → Set
  V x = El (D x)

  Back = (x : U) → V x → V o
  Law : Back → Set
  Law B = (d : V o) → B o d ≡ d

  -- A result may vary with x without depending on the late witness.
  Vary = (P : U → Code) → (V o → El (P o)) → (x : U) → V x → El (P x)
  Computes : Vary → Set
  Computes e = ∀ P c d → e P c o d ≡ c d

  varying : Back → Vary
  varying B P c x d = r P (c (B x d)) x
  varying-law : (B : Back) → Law B → Computes (varying B)
  varying-law B e P c d = compute P (c (B o d)) ∙ cong c (e d)

  identity : Vary → Back
  identity e = e (λ _ → D o) (λ d → d)
  identity-law : (e : Vary) → Computes e → Law (identity e)
  identity-law e ok = ok (λ _ → D o) (λ d → d)

  module Dependent (C : (x : U) → V x → Code)
                   (c : (d : V o) → El (C o d)) where
    Section = (x : U) (d : V x) → El (C x d)
    Beta : Section → Set
    Beta t = ∀ d → t o d ≡ c d

    -- A varying input may already be a retract of an old telescope K.
    -- Run the old eliminator with k:K in the prefix and then specialize.
    module Retract (K : Set) (enc : (x : U) → V x → K)
                   (dec : (x : U) → K → V x)
                   (round : ∀ x d → dec x (enc x d) ≡ d) where
      cast : ∀ x {a b} → a ≡ b → El (C x a) → El (C x b)
      cast x refl y = y

      family : K → U → Code
      family k t = C t (dec t k)

      run : Section
      run x d = cast x (round x d)
        (r (family (enc x d)) (c (dec o (enc x d))) x)

      respects : ∀ {a b} (p : a ≡ b) → cast o p (c a) ≡ c b
      respects refl = refl

      beta : Beta run
      beta d = cong (cast o (round o d))
        (compute (family (enc o d)) (c (dec o (enc o d)))) ∙ respects (round o d)

    -- It suffices to encode this one point client, apply at every
    -- index, and compute at the point. No uniqueness is used.
    module CodeForClient (Q : U → Code)
                         (apply : (x : U) → El (Q x) → (d : V x) → El (C x d))
                         (q : El (Q o)) (ok : ∀ d → apply o q d ≡ c d) where
      run : Section
      run x = apply x (r Q q x)

      beta : Beta run
      beta d = cong (λ a → apply o a d) (compute Q q) ∙ ok d
