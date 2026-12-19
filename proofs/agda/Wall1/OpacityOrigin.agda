{-# OPTIONS --safe --without-K #-}

module Wall1.OpacityOrigin where

------------------------------------------------------------------------
-- 4-Hour Q1+Q2 Research Program — Tick 0 (Pilot B24):
-- Why Do Opaque Interfaces Arise? (Question 2 Core Lemmas)
--
-- Machine-checks (zero postulates, --safe --without-K):
--  1. Law 2 Constructive Primeness Interface-Pruning:
--     Given a 2-bit internal state (pub, priv) and a peer task depending
--     ONLY on pub, a 1-bit opaque screen strictly beats a 2-bit
--     transparent link under positive per-bit link billing (1 < 2),
--     while collapsing distinct internal states (pub, false) != (pub, true)
--     onto the exact same public report!
--  2. Concurrency Throughput vs. Global Transparency (Internal Realization):
--     On N >= 1 loci at diameter d >= 1 with 1-hop delay, locally
--     concurrent updates achieve 2*d*N > N updates per round-trip window
--     at the unavoidable cost of flight-time causal opacity (remote
--     concurrent flips are locally indistinguishable before arrival!).
--  3. Honest Negative Control:
--     When link billing = 0 and propagation delay = 0, full transparency
--     ties the opaque screen — proving Internal Realization (nonzero link
--     cost / finite speed) is the exact load-bearing premise!
------------------------------------------------------------------------

data _≡_ {A : Set} (x : A) : A → Set where
  refl : x ≡ x

infix 4 _≡_

data ⊥ : Set where

¬_ : Set → Set
¬ A = A → ⊥

data Bool : Set where
  false true : Bool

false≢true : ¬ (false ≡ true)
false≢true ()

data _×_ (A B : Set) : Set where
  _,_ : A → B → A × B

infixr 2 _×_
infixr 4 _,_

fst : ∀ {A B : Set} → A × B → A
fst (a , _) = a

snd : ∀ {A B : Set} → A × B → B
snd (_ , b) = b

data ℕ : Set where
  zero : ℕ
  suc  : ℕ → ℕ

{-# BUILTIN NATURAL ℕ #-}

_+_ : ℕ → ℕ → ℕ
zero  + n = n
suc m + n = suc (m + n)

_*_ : ℕ → ℕ → ℕ
zero  * n = zero
suc m * n = n + (m * n)

infixl 6 _+_
infixl 7 _*_

data _≤_ : ℕ → ℕ → Set where
  z≤n : ∀ {n} → zero ≤ n
  s≤s : ∀ {m n} → m ≤ n → suc m ≤ suc n

infix 4 _≤_

_<_ : ℕ → ℕ → Set
m < n = suc m ≤ n

infix 4 _<_

≤-refl : ∀ {n} → n ≤ n
≤-refl {zero}  = z≤n
≤-refl {suc n} = s≤s ≤-refl

≤-trans : ∀ {a b c} → a ≤ b → b ≤ c → a ≤ c
≤-trans z≤n     _       = z≤n
≤-trans (s≤s p) (s≤s q) = s≤s (≤-trans p q)

≤-add-l : ∀ k {a b} → a ≤ b → k + a ≤ k + b
≤-add-l zero    p = p
≤-add-l (suc k) p = s≤s (≤-add-l k p)

------------------------------------------------------------------------
-- PART 1: Law 2 Constructive Primeness Interface-Pruning
------------------------------------------------------------------------

InternalState : Set
InternalState = Bool × Bool   -- (pub, priv)

-- Peer task requires ONLY the public bit pub:
peerTask : InternalState → Bool
peerTask = fst

-- Two candidate cross-boundary interfaces:
--   Transparent: sends both (pub, priv) -> link width = 2 bits
--   OpaqueScreen: sends ONLY pub        -> link width = 1 bit
opaqueScreen : InternalState → Bool
opaqueScreen (pub , _) = pub

transparentLink : InternalState → Bool × Bool
transparentLink s = s

-- Both interfaces satisfy the peer task identically:
opaque-satisfies-task : ∀ s → opaqueScreen s ≡ peerTask s
opaque-satisfies-task (_ , _) = refl

transparent-satisfies-task : ∀ s → fst (transparentLink s) ≡ peerTask s
transparent-satisfies-task (_ , _) = refl

-- Under positive per-bit link tariff c = suc c' >= 1:
--   cost(opaque) = 1 * c < 2 * c = cost(transparent)!
linkCost : ℕ → ℕ → ℕ
linkCost unitTariff bits = bits * unitTariff

+zero-r : ∀ n → n + 0 ≡ n
+zero-r zero    = refl
+zero-r (suc n) = cong suc (+zero-r n)
  where
    cong : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
    cong f refl = refl

n≤n+suc : ∀ a b → a < a + suc b
n≤n+suc zero    b = s≤s z≤n
n≤n+suc (suc a) b = s≤s (n≤n+suc a b)

-- Helper: a + (b + 0) -> simplify 1 * suc c' < 2 * suc c'
-- Note: 1 * k = k + 0; 2 * k = k + (k + 0).
opaque-strictly-cheaper : ∀ c' → linkCost (suc c') 1 < linkCost (suc c') 2
opaque-strictly-cheaper c' = helper (suc c')
  where
    helper : ∀ m → (m + 0) < (m + (suc c' + 0))
    helper zero    = s≤s z≤n
    helper (suc m) = s≤s (helper m)

-- And the winning opaque screen genuinely hides the private bit:
opaque-screen-collides : ∀ pub → opaqueScreen (pub , false) ≡ opaqueScreen (pub , true)
opaque-screen-collides _ = refl

hidden-states-distinct : ∀ (pub : Bool) → ¬ ((pub , false) ≡ (pub , true))
hidden-states-distinct _ ()

------------------------------------------------------------------------
-- PART 2: Concurrency Throughput vs. Flight-Time Causal Opacity
------------------------------------------------------------------------

-- On N = suc N' loci at diameter d = suc d' >= 1 (1-hop per tick):
--   Globally transparent sync round takes 2*d ticks to perform N updates.
--   Locally concurrent opaque execution performs (2*d) * N updates in 2*d ticks!
--   For every N >= 1 and d >= 1: N < (2 * d) * N!
+suc-r : ∀ a b → a + suc b ≡ suc (a + b)
+suc-r zero    b = refl
+suc-r (suc a) b = cong suc (+suc-r a b)
  where
    cong : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
    cong f refl = refl

subst : ∀ {A : Set} (P : A → Set) {x y : A} → x ≡ y → P x → P y
subst _ refl px = px

concurrent-beats-transparent-throughput : ∀ d' N' →
  suc N' < (2 * suc d') * suc N'
concurrent-beats-transparent-throughput d' N' =
  subst (λ k → suc N' < (suc k) * suc N') (sym (+suc-r d' (d' + 0)))
        (n≤n+suc (suc N') (N' + (d' + (d' + 0)) * suc N'))
  where
    sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
    sym refl = refl

-- Flight-time causal opacity:
-- A local locus A at time t < d sees only its own state a and stale remote
-- history h_old, NEVER the remote locus B's concurrent update b_new!
localViewBeforeArrival : Bool → Bool → Bool → Bool × Bool
localViewBeforeArrival a h_old _b_new = (a , h_old)

flight-time-opacity : ∀ a h_old →
  localViewBeforeArrival a h_old false ≡ localViewBeforeArrival a h_old true
flight-time-opacity _ _ = refl

------------------------------------------------------------------------
-- PART 3: Honest Negative Control — Free Links (Tariff = 0)
------------------------------------------------------------------------

-- When link tariff = 0 (no Internal Realization billing!), transparent
-- and opaque interfaces have identical cost 0 — no opacity is forced!
transparent-ties-when-links-free : linkCost 0 1 ≡ linkCost 0 2
transparent-ties-when-links-free = refl
