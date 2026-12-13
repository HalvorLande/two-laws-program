{-# OPTIONS --safe --without-K #-}

module Wall1.OriginFuture where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.List using (List; []; _∷_)
open import LawV2.SelfContainmentGenerativity
  using (⊤; tt; ⊥; ¬_; _≤_; z≤n; s≤s; ≤-trans)
open import Wall1.ReverseOrder using (pad; absurd)
open import Wall1.OriginCompetition using (module Graph)

-- New equations with separate endpoints. No graph path from another
-- pair can provide the missing inverse. A finite list cannot cover all.
module Islands where
  data Slot : Set where
    old new : Nat → Slot

  data Rule : Slot → Slot → Set where
    compute : ∀ i → Rule (old i) (new i)

  open Graph Rule

  data In (i : Nat) : List Nat → Set where
    first : ∀ {l} → In i (i ∷ l)
    next : ∀ {l j} → In i l → In i (j ∷ l)

  budget : List Nat → Nat
  budget [] = zero
  budget (i ∷ l) = suc i + budget l

  below : ∀ {i l} → In i l → suc i ≤ budget l
  below {i} {i ∷ l} first = extend (suc i)
    where
    extend : ∀ n → n ≤ n + budget l
    extend zero = z≤n
    extend (suc n) = s≤s (extend n)
  below {l = j ∷ l} (next p) = ≤-trans (below p) (pad (suc j) (budget l))

  module Ledger (l : List Nat) where
    permit : Slot → Slot → Set
    permit (old i) _ = In i l
    permit (new i) _ = ⊥
    module Bare = Language permit ⊥

    -- An invariant for every intermediate slot.
    Known : Slot → Set
    Known (old i) = In i l
    Known (new _) = ⊤

    preserve : ∀ {x y} → Walk permit x y → Known x → Known y
    preserve idle k = k
    preserve (go (compute i)) k = tt
    preserve (back (compute i) p) k = p
    preserve (join r s) k = preserve s (preserve r k)

    need : ∀ i → Bare.Port (new i) (old i) → In i l
    need i p = preserve (Bare.without-arrows (λ ()) p) tt

    enough : ∀ i → In i l → Bare.Port (new i) (old i)
    enough i k = Bare.special (compute i) k (Bare.var top)

    fresh = budget l
    misses : ¬ Bare.Port (new fresh) (old fresh)
    misses p = absurd (below (need fresh p))

  schema : ∀ i → Schema.Port (new i) (old i)
  schema i = Schema.special (compute i) tt (Schema.var top)

  arrows : ∀ i → Arrow.Port (new i) (old i)
  arrows i = to-arrow (schema i)

-- Infinitely many new computations, all between the endpoints of
-- an old one. Even a single ground return closes every detour.
module Detours where
  data Slot : Set where
    a b : Slot
    mid : Nat → Slot

  data Rule : Slot → Slot → Set where
    old : Rule a b
    enter : ∀ i → Rule a (mid i)
    leave : ∀ i → Rule (mid i) b

  open Graph Rule
  data Permit : Slot → Slot → Set where
    once : Permit a b

  module Bare = Language Permit ⊥

  close : ∀ {x y} → Rule x y → Walk Permit y x
  close old = back old once
  close (enter i) = join (go (leave i)) (back old once)
  close (leave i) = join (back old once) (go (enter i))

  every : ∀ {x y} → Rule x y → Bare.Port y x
  every e = Bare.replay (close e) (Bare.var top)
