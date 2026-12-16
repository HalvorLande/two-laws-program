{-# OPTIONS --safe --without-K #-}

module Wall1.TransportLeibniz where

-- Semantic scope. Run a b = (F : A → Set) → F a → F b is in Set₁.
-- Every predicate passed to a Run below has small values. The first
-- two tests use functions, but need neither identity nor pair predicates.
-- This does not introduce a formation rule or grant a runtime receipt.
open import Wall1.DependentReplay using (Run; chain)

private variable
  A B : Set
  x y : A

idle : Run x x
idle F d = d

-- An admissible class of predicates would have to include this arrow
-- family to derive reversal. It is not a reversal of the original
-- certified computation, nor a law that its action has an inverse.
reverse : Run x y → Run y x
reverse {x = x} e F = e (λ z → F z → F x) (λ d → d)

push : (h : A → B) → Run x y → Run (h x) (h y)
push h e Q = e (λ a → Q (h a))

-- For the Unit example read x = r, y = star, f z = E P v z.
-- outer is the constructor comparison. inner compares r to star.
module Graph {A : Set} {x y : A} (inner : Run x y)
             (P : A → Set) (f : (z : A) → P z)
             {v : P y} (outer : Run (f y) v) where

  -- A section used as the varying argument of the predicate.
  -- We never call inner P in this construction.
  along : (D : (z : A) → P z → Set) → D x (f x) → D y v
  along D d = outer (D y) (inner (λ z → D z (f z)) d)

  Clients : P x → Set₁
  Clients m = (D : (z : A) → P z → Set) → D x m → D y v

  publish : (m : P x) → Run m (f x) → Clients m
  publish m h D d = along D (h (D x) d)

  -- A much smaller schema suffices to recover the old comparison.
  -- The answer type Q(f x) is fixed. The client only quantifies over
  -- maps from the current fibre to the starting fibre.
  Probe : (P x → Set) → (z : A) → P z → Set
  Probe Q z b = ((k : P z → P x) → Q (k b) → Q (k (f z))) → Q (f x)

  Tests : P x → Set₁
  Tests m = (Q : P x → Set) → Probe Q x m → Probe Q y v

  restrict : (m : P x) → Clients m → Tests m
  restrict m c Q = c (Probe Q)

  recover : (m : P x) → Tests m → Run m (f x)
  recover m tests Q q = tests Q (λ h → h (λ d → d) q)
    (λ k → reverse outer (λ b → Q (k b)))

  read : (m : P x) → Clients m → Run m (f x)
  read m c = recover m (restrict m c)

  -- A supplied function could be the actual action inner P. We
  -- characterize what is needed even for an independent implementation.
  module At (τ : P x → P y) where
    Observed : P x → Set₁
    Observed m = Run (τ m) v

    Section : Set₁
    Section = Run (τ (f x)) (f y)

    Reflects : Set₁
    Reflects = (m : P x) → Run (τ m) (τ (f x)) → Run m (f x)

    Forward Backward : Set₁
    Forward = (m : P x) → Clients m → Observed m
    Backward = (m : P x) → Observed m → Clients m

    -- The forward direction is equivalent to a single section test.
    forward : Section → Forward
    forward h m c = chain (push τ (read m c)) (chain h outer)

    section : Forward → Section
    section law = chain (law (f x) along) (reverse outer)

    -- Given that test, the converse asks precisely for reflection
    -- at f x. Full injectivity on all pairs is unnecessary.
    backward : Section → Reflects → Backward
    backward h reflect m t = publish m (reflect m
      (chain t (reverse (chain h outer))))

    reflects : Section → Backward → Reflects
    reflects h law m t = read m (law m (chain t (chain h outer)))

    -- A local left inverse with a comparison at each argument is
    -- sufficient. It need not be the action of the reversed receipt.
    split : (back : P y → P x) → ((m : P x) → Run (back (τ m)) m) → Reflects
    split back cancels m same = chain (reverse (cancels m))
      (chain (push back same) (cancels (f x)))

  module Actual = At (inner P)
