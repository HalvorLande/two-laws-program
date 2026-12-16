{-# OPTIONS --safe --without-K #-}

module Wall1.TransportLeibnizCover where

-- Only small predicates, dependent function formation and application
-- are used below. No identity family, sum type or large-valued
-- predicate is supplied to a comparison. Run itself lives in Set₁.
-- This is a theorem under explicit closure assumptions on clients.
open import Wall1.DependentReplay using (Run; chain)
open import Wall1.TransportLeibniz using (reverse; push; module Graph)

module Cover {A : Set} {x y : A} (inner : Run x y)
             (P : A → Set) (use : P y → ∀ z → P z)
             (β : (v : P y) → Run (use v y) v) where
  pick : P y → P x
  pick v = use v x

  -- If a predicate is inhabited at all outputs of the old section
  -- at x, it is inhabited everywhere in that fibre. This argument
  -- does not use any naturality property of the supplied transport.
  Trial : (P x → Set) → A → Set
  Trial Q z = (k : P z → P x) → ((v : P y) → Q (k (use v z))) → (m : P z) → Q (k m)

  at-point : (Q : P x → Set) → Trial Q y
  at-point Q k h v = β v (λ a → Q (k a)) (h v)

  cover : (Q : P x → Set) → ((v : P y) → Q (pick v)) → (m : P x) → Q m
  cover Q h = reverse inner (Trial Q) (at-point Q) (λ d → d) h

  -- Every section agrees at x with the chosen one for its method at y.
  follows : (f : ∀ z → P z) → Run (f x) (pick (f y))
  follows f = Graph.read inner P (use (f y)) (β (f y)) (f x)
    (λ D → inner (λ z → D z (f z)))

  -- Any two maps into the same type agree everywhere if they agree
  -- on the old outputs. Test one small implication at a time.
  compare : {B : Set} (h k : P x → B) →
            ((v : P y) → Run (h (pick v)) (k (pick v))) →
            (m : P x) → Run (h m) (k m)
  compare h k on-old m Q = cover (λ a → Q (h a) → Q (k a)) (λ v → on-old v Q) m

  Pass : (P x → P y) → Set₁
  Pass τ = (v : P y) → Run (τ (pick v)) v

  unique : (τ σ : P x → P y) → Pass τ → Pass σ → (m : P x) → Run (τ m) (σ m)
  unique τ σ t s = compare τ σ (λ v → chain (t v) (reverse (s v)))

  -- A left inverse on the exposed seeds is already a right inverse
  -- at every old input, in the sense of predicate comparisons.
  inverse : (τ : P x → P y) → Pass τ → (m : P x) → Run (pick (τ m)) m
  inverse τ t = compare (λ a → pick (τ a)) (λ a → a) (λ v → push pick (t v))

  carries : (τ : P x → P y) → Pass τ → (f : ∀ z → P z) → Run (τ (f x)) (f y)
  carries τ t f = chain (push τ (follows f)) (t (f y))

  module Each (τ : P x → P y) (ok : Pass τ) (v : P y) where
    module C = Graph.At inner P (use v) (β v) τ

    agrees : C.Section
    agrees = carries τ ok (use v)

    sound : C.Forward
    sound = C.forward agrees

    complete : C.Backward
    complete = C.backward agrees (C.split pick (inverse τ ok))

-- The inner receipt and the candidate response may even be different.
-- Set τ = inner to test that receipt itself. Neither operation need be
-- represented by a path to state or prove the result.
module All {A : Set} {x y : A} (inner : Run x y)
           (use : (P : A → Set) → P y → ∀ z → P z)
           (β : (P : A → Set) (v : P y) → Run (use P v y) v)
           (τ : Run x y) where
  module C (P : A → Set) = Cover inner P (use P) (β P)

  Tests : Set₁
  Tests = (P : A → Set) → C.Pass P (τ P)

  Commutes : Set₁
  Commutes = (P Q : A → Set) (k : ∀ z → P z → Q z) (m : P x) →
             Run (τ Q (k x m)) (k y (τ P m))

  -- One constant endomorphism of each fibre per original section.
  -- There is no need for a separate inhabited constant family.
  ready : Commutes → Tests
  ready n P v = chain (n P P (λ z _ → use P v z) (use P v x)) (β P v)

  -- It suffices to expose the old sections. Test first on a method v
  -- and the section z ↦ k z (use P v z), then extend by cover.
  naturality : Tests → Commutes
  naturality t P Q k = C.compare P (λ m → τ Q (k x m)) (λ m → k y (τ P m))
    (λ v → chain (C.carries Q (τ Q) (t Q) (λ z → k z (use P v z)))
                 (push (k y) (chain (β P v) (reverse (t P v)))))
