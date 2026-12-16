{-# OPTIONS --safe --without-K #-}

module Wall1.TransportCanonical where

-- Assuming small arrows and a section at each seed, construct a
-- coherent action from any index back to the point. No supplied
-- comparison from x to y and no identity predicate are needed.
open import Wall1.DependentReplay using (Run; chain)
open import Wall1.TransportLeibniz using (module Graph; reverse; push)
open import Wall1.TransportLeibnizCover using (module All)

module Build {A : Set} (y : A)
    (use : (P : A → Set) → P y → ∀ z → P z)
    (β : (P : A → Set) (v : P y) → Run (use P v y) v) where

  Arrow : (A → Set) → A → Set
  Arrow P z = P z → P y

  h : (P : A → Set) (z : A) → P z → P y
  h P = use (Arrow P) (λ w → w)

  -- The function-valued motive already gives the required type.
  go : (x : A) → Run x y
  go x P = h P x

  -- Even at a free x, just ONE local arrow motive for each Q
  -- suffices. At the point, vary the method and then the function.
  -- The large type of Run is never supplied as a motive.
  at : (x : A) (P : A → Set) (v : P y) → Run (h P x (use P v x)) v
  at x P v Q = use (λ z → Q (h P z (use P v z)) → Q v)
    (λ q → β (Arrow P) (λ w → w) (λ k → Q (k v))
         (β P v (λ b → Q (h P y b)) q)) x

  module At (x : A) where
    module H = All (go x) use β (go x)
    module Law (τ : Run x y) = All (go x) use β τ

    natural : H.Commutes
    natural = H.naturality (at x)

    inverse : (P : A → Set) (m : P x) → Run (use P (go x P m) x) m
    inverse P = H.C.inverse P (go x P) (at x P)

    -- An independent presentation of the original computation at x
    -- may not have the same action on all predicates.
    module Compare (τ : Run x y) where
      module T = Law τ
      Represents : Set₁
      Represents = ∀ P m → Run (τ P m) (go x P m)

      read : T.Tests → Represents
      read ok P = H.C.unique P (τ P) (go x P) (ok P) (at x P)

      write : Represents → T.Tests
      write same P v = chain (same P (use P v x)) (at x P v)

      -- The nested test on just the seed h(P,x,m) suffices at m.
      one : (P : A → Set) (m : P x) →
            Run (τ P (use P (go x P m) x)) (go x P m) → Run (τ P m) (go x P m)
      one P m test = chain (reverse (push (τ P) (inverse P m))) test

    -- At a certified index x→y, a second route for the same
    -- comparison uses the three predicates tested in the native probe.
    three : (inner : Run x y) (P : A → Set) (v : P y) → Run (go x P (use P v x)) v
    three inner P v Q q = β (Arrow P) (λ w → w) (λ k → Q (k v))
      (Graph.along inner P (use P v) (β P v) (λ z b → Q (h P z b)) q)
