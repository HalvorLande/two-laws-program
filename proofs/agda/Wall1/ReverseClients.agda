{-# OPTIONS --safe --without-K #-}

module Wall1.ReverseClients where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Wall1.ReverseOrder
open import LawV2.SelfContainmentGenerativity
  using (⊥; _≤_; z≤n; s≤s; ≤-trans; ≤-refl; cong)

module Clients {X : Set} where
  T = Tree X

  record Client : Set₁ where
    constructor client
    field
      at : T → Set
      act : ∀ {x y} → x ⇒ y → at x → at y

  open Client

  -- Passing an arbitrary external continuation needs no negative
  -- object predicate, but changes the direction on continuations.
  pre : (D : Client) {x y : T} → x ⇒ y → {R : Set} →
        (at D y → R) → (at D x → R)
  pre D p k e = k (act D p e)

  Return : T → T → Set₁
  Return x y = (D : Client) → at D y → at D x

  available : {x y : T} → y ⇒ x → Return x y
  available p D = act D p

  detect : {x y : T} → Return x y → y ⇒ x
  detect {y = y} r = r (client (y ⇒_) cut′) stay
    where
    cut′ : ∀ {u v} → u ⇒ v → y ⇒ u → y ⇒ v
    cut′ p q = cut q p

  -- Here the arrow family must itself accept forward action.
  Negative : T → T → Set₁
  Negative x y = (D : Client) → (at D x → at D x) → (at D y → at D x)

  run : {x y : T} → Negative x y → Return x y
  run h D = h D (λ z → z)

  lift-return : {x y : T} → Return x y → Negative x y
  lift-return r D k z = k (r D z)

  -- Even with functoriality and complete independence of the route
  -- there is a decidable support distinguishing every strict descent.
  small : T → Client
  small y = client (λ t → size t ≤ size y)
                   (λ p q → ≤-trans (bound (progress p)) q)

  unique : ∀ {m n} (p q : m ≤ n) → p ≡ q
  unique z≤n z≤n = refl
  unique (s≤s p) (s≤s q) = cong s≤s (unique p q)

  unit-law : ∀ y {x} (e : at (small y) x) → act (small y) stay e ≡ e
  unit-law y e = unique _ _

  cut-law : ∀ y {a b c} (p : a ⇒ b) (q : b ⇒ c) (e : at (small y) a) →
            act (small y) (cut p q) e ≡ act (small y) q (act (small y) p e)
  cut-law y p q e = unique _ _

  coherent : ∀ y {a b} (p q : a ⇒ b) (e : at (small y) a) →
             act (small y) p e ≡ act (small y) q e
  coherent y p q e = unique _ _

  separate : {x y : T} → x ⇒ y → (x ≡ y → ⊥) →
             (at (small y) y → at (small y) x) → ⊥
  separate p ne r with progress p
  ... | same = ne refl
  ... | less h = absurd (≤-trans h (r ≤-refl))

-- Strengthen the size test to all substitutions into arbitrary sets
-- of leaves. The bound travels with the context. Compare evidence
-- pointwise, avoiding any function extensionality assumption.
Stable : {X : Set} → Tree X → Tree X → Set₁
Stable {X} y x = {Y : Set} → (f : X → Tree Y) → size (plug f x) ≤ size (plug f y)

move : {X : Set} {x y z : Tree X} → x ⇒ y → Stable z x → Stable z y
move p e f = ≤-trans (bound (progress (specialize f p))) (e f)

seed : {X : Set} (y : Tree X) → Stable y y
seed y f = ≤-refl

compose : {X Y Z : Set} (f : X → Tree Y) (g : Y → Tree Z) (x : Tree X) →
          plug g (plug f x) ≡ plug (λ i → plug g (f i)) x
compose f g (v i) = refl
compose f g (node k x y) rewrite compose f g x | compose f g y = refl

reindex : {X Y : Set} {x y : Tree X} (f : X → Tree Y) →
          Stable y x → Stable (plug f y) (plug f x)
reindex {x = x} {y} f e g rewrite compose f g x | compose f g y =
  e (λ i → plug g (f i))

identity : {X : Set} (x : Tree X) → plug v x ≡ x
identity (v i) = refl
identity (node k x y) rewrite identity x | identity y = refl

here : {X : Set} {x y : Tree X} → Stable y x → size x ≤ size y
here {x = x} {y} e with e v
... | h rewrite identity x | identity y = h

stable-separation : {X : Set} {x y : Tree X} → x ⇒ y → (x ≡ y → ⊥) →
                    (Stable y y → Stable y x) → ⊥
stable-separation {y = y} p ne r with progress p
... | same = ne refl
... | less h = absurd (≤-trans h (here (r (seed y))))
