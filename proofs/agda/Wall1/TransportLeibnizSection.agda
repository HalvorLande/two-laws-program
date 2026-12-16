{-# OPTIONS --safe --without-K #-}

module Wall1.TransportLeibnizSection where

-- Semantic representation, using small identity families in Agda.
-- There is no identity reflection, function extensionality or UIP.
-- These identity families need not be present in the object language.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Wall1.DependentReplay
  using (Run; tr; extract; by-path; Natural; natural; represented; ap; sym; _∙_)
open import Wall1.TransportLeibniz using (idle; reverse; module Graph)
open import Wall1.DependentReplay using (chain)

private variable
  A : Set
  x y : A

section : (P : A → Set) (f : ∀ z → P z) (p : x ≡ y) → tr P p (f x) ≡ f y
section P f refl = refl

cancel : (P : A → Set) (p : x ≡ y) (a : P x) → tr P (sym p) (tr P p a) ≡ a
cancel P refl a = refl

reflect : (P : A → Set) (p : x ≡ y) (a b : P x) → tr P p a ≡ tr P p b → a ≡ b
reflect P refl _ _ h = h

-- The small predicate x ≡ - gives one comparison whose behaviour is
-- coherent on all sections. Selecting it need not preserve the action
-- of the given evidence on arbitrary predicates.
module Canonical {A : Set} {x y : A} (e : Run x y) where
  p = extract e

  move : Run x y
  move = by-path p

  module For (P : A → Set) (f : ∀ z → P z) {v : P y} (β : Run (f y) v) where
    module G = Graph e P f β
    module Test = G.At (move P)

    carries : Test.Section
    carries = by-path (section P f p)

    sends : Test.Forward
    sends = Test.forward carries

    detects : Test.Backward
    detects = Test.backward carries (Test.split (tr P (sym p)) (λ m → by-path (cancel P p m)))

    -- With natural evidence the original action itself works.
    acts : Natural e → G.Actual.Section
    acts n = by-path (represented e n P (f x) ∙ section P f p)

    reflects : Natural e → G.Actual.Reflects
    reflects n = G.Actual.split (tr P (sym p)) (λ m → by-path
      (ap (tr P (sym p)) (represented e n P m) ∙ cancel P p m))

    on-receipt : Natural e → G.Actual.Forward
    on-receipt n = G.Actual.forward (acts n)

    from-receipt : Natural e → G.Actual.Backward
    from-receipt n = G.Actual.backward (acts n) (reflects n)

  -- If x and y are related, a supply of sections through arbitrary
  -- methods at y also covers every method at x. Only the point
  -- comparison and its application to one small predicate are used.
  module Fibre (P : A → Set) (use : P y → ∀ z → P z)
               (β : (v : P y) → Run (use v y) v) where
    pick : P y → P x
    pick v = use v x

    hit : (v : P y) → move P (pick v) ≡ v
    hit v = section P (use v) p ∙ extract (β v)

    covers : (m : P x) → pick (move P m) ≡ m
    covers m = reflect P p _ _ (hit (move P m))

    -- A single test at the method move P m determines the action at
    -- m. The candidate τ can be any map between the two fibres.
    module Test (τ : P x → P y) where
      Preserves : Set₁
      Preserves = (v : P y) → Run (τ (pick v)) v

      at : (m : P x) → Run (τ (pick (move P m))) (move P m) → τ m ≡ move P m
      at m h = ap τ (sym (covers m)) ∙ extract h

      required : Preserves → (m : P x) → τ m ≡ move P m
      required ok m = at m (ok (move P m))

      enough : ((m : P x) → τ m ≡ move P m) → Preserves
      enough h v = by-path (h (pick v) ∙ hit v)

      -- Passing this family of section tests forces both directions
      -- of the graph test, without a separate reflection assumption.
      module Each (v : P y) where
        module G = Graph e P (use v) (β v)
        module C = G.At τ

        section-test : Run (τ (pick v)) v → C.Section
        section-test ok = chain ok (reverse (β v))

        forward : Run (τ (pick v)) v → C.Forward
        forward ok = C.forward (section-test ok)

        backward : Preserves → C.Backward
        backward ok = C.backward (section-test (ok v))
          (C.split pick (λ m → by-path (ap pick (required ok m) ∙ covers m)))

  -- Quantification over the old Use and Compute schema at all small
  -- families is an explicit premise. Only the generated sections are
  -- tested. No independent maps of predicates are requested as input.
  module All (use : (P : A → Set) → P y → ∀ z → P z)
             (β : (P : A → Set) (v : P y) → Run (use P v y) v) where
    Tests : Set₁
    Tests = (P : A → Set) (v : P y) → Run (e P (use P v x)) v

    ready : Natural e → Tests
    ready n P = Fibre.Test.enough P (use P) (β P) (e P) (represented e n P)

    agreement : Tests → (P : A → Set) (m : P x) → e P m ≡ move P m
    agreement h P = Fibre.Test.required P (use P) (β P) (e P) (h P)

    naturality : Tests → Natural e
    naturality h P Q k d = agreement h Q (k x d)
      ∙ natural p P Q k d ∙ ap (k y) (sym (agreement h P d))
