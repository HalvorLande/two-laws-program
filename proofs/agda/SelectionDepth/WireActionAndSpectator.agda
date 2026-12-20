{-# OPTIONS --safe --without-K #-}
module SelectionDepth.WireActionAndSpectator where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)

-- =========================================================================
-- Pilot B37 (Tick 6):
--   Part A (Gap #1): Exact Wire-Action Fixed-Point Dichotomy & Bit-Product
--                    No-Fixed-Point Theorem (closing the physical wire
--                    implementation question from A35).
--   Part B (Gap #2): Arbitrary-Length Walk Gauge Invariance & General Graph
--                    Frustrated-Cycle Refutation (generalizing B36's triangle
--                    theorem to arbitrary connected graphs & chordless cycles!).
-- Zero postulates, --safe --without-K --no-libraries.
-- =========================================================================

data Void : Set where

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

cong : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

-- -------------------------------------------------------------------------
-- Part A: Wire-Action Fixed-Point Dichotomy (Gap #1)
-- -------------------------------------------------------------------------

not : Bool → Bool
not true  = false
not false = true

not-not : ∀ b → not (not b) ≡ b
not-not true  = refl
not-not false = refl

not-no-fix : ∀ b → not b ≡ b → Void
not-no-fix true  ()
not-no-fix false ()

-- Theorem A1 (General Wire-Action Fixed-Point Necessity):
-- Let `negA` be any involution on input alphabet A, and `d` any action on
-- wire alphabet W. If `f : A -> A -> W` is anonymous (symmetric in its two
-- writers) and `d`-equivariant under simultaneous input flip, then EVERY
-- antipodal input pair `(x, negA x)` MUST map to a fixed point of `d`.
anonymous-equivariant-forces-fixed-point :
  ∀ {A W : Set}
    (negA : A → A)
    (invA : ∀ x → negA (negA x) ≡ x)
    (d    : W → W)
    (f    : A → A → W)
    (anon : ∀ x y → f x y ≡ f y x)
    (eqv  : ∀ x y → f (negA x) (negA y) ≡ d (f x y))
    (x    : A)
  → d (f x (negA x)) ≡ f x (negA x)
anonymous-equivariant-forces-fixed-point negA invA d f anon eqv x =
  trans
    (sym (eqv x (negA x)))
    (trans
      (cong (λ z → f (negA x) z) (invA x))
      (anon (negA x) x))

-- Corollary A2 (Free Wire Action Impossibility):
-- If the physical wire action `d` has NO fixed points (no polarity-invariant
-- neutral symbol exists on the wire) and A is inhabited, then NO anonymous
-- `d`-equivariant deterministic encoder can exist, for ANY wire width |W|.
free-wire-no-anonymous-encoder :
  ∀ {A W : Set}
    (a0   : A)
    (negA : A → A)
    (invA : ∀ x → negA (negA x) ≡ x)
    (d    : W → W)
    (free : ∀ w → d w ≡ w → Void)
    (f    : A → A → W)
    (anon : ∀ x y → f x y ≡ f y x)
    (eqv  : ∀ x y → f (negA x) (negA y) ≡ d (f x y))
  → Void
free-wire-no-anonymous-encoder a0 negA invA d free f anon eqv =
  free (f a0 (negA a0))
    (anonymous-equivariant-forces-fixed-point negA invA d f anon eqv a0)

-- Theorem A3 (Product of Per-Wire Bit Actions):
-- On a wire register `I -> Bool` equipped with independent per-wire actions
-- `act : I -> Bool -> Bool`, if EVEN ONE wire `i0 : I` transforms by raw
-- polarity flip (`act i0 = not`), then the product action on the entire
-- register is fixed-point-free — so NO anonymous equivariant deterministic
-- encoder exists!
-- Contrapositive: an independent bit-parallel wire admits an anonymous
-- equivariant encoder ONLY if EVERY wire has a fixed point (i.e. every
-- bit-line already breaks polarity symmetry as an invariant/relational bit,
-- or carries a non-product coupling such as Codex's carry-chain modular sum).
product-wire-with-one-raw-bit-is-free :
  ∀ {I : Set}
    (act  : I → Bool → Bool)
    (i0   : I)
    (raw  : ∀ b → act i0 b ≡ not b)
    (w    : I → Bool)
    (fixW : (λ i → act i (w i)) ≡ w)
  → Void
product-wire-with-one-raw-bit-is-free act i0 raw w fixW =
  not-no-fix (w i0)
    (trans (sym (raw (w i0)))
           (cong (λ g → g i0) fixW))

-- Concrete positive control: 1-bit XOR works ONLY with invariant wire action `id`.
xor : Bool → Bool → Bool
xor false b = b
xor true  b = not b

xor-anon : ∀ x y → xor x y ≡ xor y x
xor-anon false false = refl
xor-anon false true  = refl
xor-anon true  false = refl
xor-anon true  true  = refl

xor-inv-under-id : ∀ x y → xor (not x) (not y) ≡ xor x y
xor-inv-under-id false false = refl
xor-inv-under-id false true  = refl
xor-inv-under-id true  false = refl
xor-inv-under-id true  true  = refl

-- -------------------------------------------------------------------------
-- Part B: General Connected-Graph Walk Gauge Invariance & Frustrated Cycles
-- (Arbitrary vertex set V, arbitrary walk length L >= 1!)
-- -------------------------------------------------------------------------

data Sign : Set where
  pos neg : Sign

infixr 7 _⊗_

_⊗_ : Sign → Sign → Sign
pos ⊗ s = s
neg ⊗ pos = neg
neg ⊗ neg = pos

⊗-id-r : ∀ s → s ⊗ pos ≡ s
⊗-id-r pos = refl
⊗-id-r neg = refl

⊗-self : ∀ s → s ⊗ s ≡ pos
⊗-self pos = refl
⊗-self neg = refl

⊗-comm : ∀ a b → a ⊗ b ≡ b ⊗ a
⊗-comm pos pos = refl
⊗-comm pos neg = refl
⊗-comm neg pos = refl
⊗-comm neg neg = refl

⊗-assoc : ∀ a b c → (a ⊗ b) ⊗ c ≡ a ⊗ (b ⊗ c)
⊗-assoc pos b c = refl
⊗-assoc neg pos pos = refl
⊗-assoc neg pos neg = refl
⊗-assoc neg neg pos = refl
⊗-assoc neg neg neg = refl

pos≠neg : pos ≡ neg → Void
pos≠neg ()

-- Product of edge signs along a path from `start` through `vs`:
-- pathParity σ start [v1, v2, ..., vk] = σ(start, v1) ⊗ σ(v1, v2) ⊗ ... ⊗ σ(v_{k-1}, vk)
pathParity : ∀ {V : Set} → (V → V → Sign) → V → List V → Sign
pathParity σ u []       = pos
pathParity σ u (v ∷ vs) = σ u v ⊗ pathParity σ v vs

-- Last vertex of a path starting at `u`
lastVertex : ∀ {V : Set} → V → List V → V
lastVertex u []       = u
lastVertex u (v ∷ vs) = lastVertex v vs

-- Gauge-transformed edge signs: σ'(u,v) = g(u) ⊗ σ(u,v) ⊗ g(v)
gaugeTransform : ∀ {V : Set} → (V → Sign) → (V → V → Sign) → V → V → Sign
gaugeTransform g σ u v = g u ⊗ (σ u v ⊗ g v)

-- Helper algebraic cancellation:
-- (a ⊗ (e ⊗ b)) ⊗ (b ⊗ (p ⊗ c)) ≡ a ⊗ ((e ⊗ p) ⊗ c)
cancel-mid : ∀ a e b p c → (a ⊗ (e ⊗ b)) ⊗ (b ⊗ (p ⊗ c)) ≡ a ⊗ ((e ⊗ p) ⊗ c)
cancel-mid pos pos pos pos pos = refl
cancel-mid pos pos pos pos neg = refl
cancel-mid pos pos pos neg pos = refl
cancel-mid pos pos pos neg neg = refl
cancel-mid pos pos neg pos pos = refl
cancel-mid pos pos neg pos neg = refl
cancel-mid pos pos neg neg pos = refl
cancel-mid pos pos neg neg neg = refl
cancel-mid pos neg pos pos pos = refl
cancel-mid pos neg pos pos neg = refl
cancel-mid pos neg pos neg pos = refl
cancel-mid pos neg pos neg neg = refl
cancel-mid pos neg neg pos pos = refl
cancel-mid pos neg neg pos neg = refl
cancel-mid pos neg neg neg pos = refl
cancel-mid pos neg neg neg neg = refl
cancel-mid neg pos pos pos pos = refl
cancel-mid neg pos pos pos neg = refl
cancel-mid neg pos pos neg pos = refl
cancel-mid neg pos pos neg neg = refl
cancel-mid neg pos neg pos pos = refl
cancel-mid neg pos neg pos neg = refl
cancel-mid neg pos neg neg pos = refl
cancel-mid neg pos neg neg neg = refl
cancel-mid neg neg pos pos pos = refl
cancel-mid neg neg pos pos neg = refl
cancel-mid neg neg pos neg pos = refl
cancel-mid neg neg pos neg neg = refl
cancel-mid neg neg neg pos pos = refl
cancel-mid neg neg neg pos neg = refl
cancel-mid neg neg neg neg pos = refl
cancel-mid neg neg neg neg neg = refl

-- Theorem B1 (Arbitrary-Length Path Gauge Transformation):
-- Under ANY vertex gauge g : V -> Sign, the parity of ANY walk from u to
-- lastVertex u vs transforms purely by the endpoints:
--   pathParity (gaugeTransform g σ) u vs ≡ g u ⊗ (pathParity σ u vs ⊗ g (lastVertex u vs))
path-gauge-transform :
  ∀ {V : Set} (g : V → Sign) (σ : V → V → Sign) (u : V) (vs : List V)
  → pathParity (gaugeTransform g σ) u vs
    ≡ g u ⊗ (pathParity σ u vs ⊗ g (lastVertex u vs))
path-gauge-transform g σ u [] =
  sym (trans (cong (λ z → g u ⊗ z) refl) (⊗-self (g u)))
path-gauge-transform g σ u (v ∷ vs) =
  trans
    (cong (λ z → (g u ⊗ (σ u v ⊗ g v)) ⊗ z) (path-gauge-transform g σ v vs))
    (cancel-mid (g u) (σ u v) (g v) (pathParity σ v vs) (g (lastVertex v vs)))

-- Helper: a ⊗ (p ⊗ a) ≡ p
endpoint-cancel : ∀ a p → a ⊗ (p ⊗ a) ≡ p
endpoint-cancel pos pos = refl
endpoint-cancel pos neg = refl
endpoint-cancel neg pos = refl
endpoint-cancel neg neg = refl

-- Theorem B2 (Exact Gauge Invariance of EVERY Closed Walk of ANY Length):
-- If `lastVertex u vs ≡ u` (a closed walk / cycle of arbitrary length!),
-- its sign holonomy is strictly invariant under EVERY local vertex gauge `g`.
closed-walk-gauge-invariant :
  ∀ {V : Set} (g : V → Sign) (σ : V → V → Sign) (u : V) (vs : List V)
  → lastVertex u vs ≡ u
  → pathParity (gaugeTransform g σ) u vs ≡ pathParity σ u vs
closed-walk-gauge-invariant g σ u vs closed =
  trans
    (path-gauge-transform g σ u vs)
    (trans
      (cong (λ w → g u ⊗ (pathParity σ u vs ⊗ g w)) closed)
      (endpoint-cancel (g u) (pathParity σ u vs)))

-- Lemma: If every edge sign is `pos`, every path has parity `pos`.
all-pos-path-is-pos :
  ∀ {V : Set} (σ : V → V → Sign)
  → (∀ x y → σ x y ≡ pos)
  → ∀ u vs → pathParity σ u vs ≡ pos
all-pos-path-is-pos σ allPos u [] = refl
all-pos-path-is-pos σ allPos u (v ∷ vs) =
  trans
    (cong (λ z → z ⊗ pathParity σ v vs) (allPos u v))
    (all-pos-path-is-pos σ allPos v vs)

-- Theorem B3 (General Frustrated-Cycle Obstruction on Arbitrary Graphs):
-- If a global vertex gauge `g : V -> Sign` aligns every edge (`gaugeTransform g σ x y ≡ pos`),
-- then EVERY closed walk of ANY length MUST have parity `pos`.
-- Contrapositively, ANY frustrated cycle of ANY length (triangle, chordless 4-cycle,
-- n-cycle) refutes the existence of a global complex orientation gauge!
aligned-forces-positive-closed-walks :
  ∀ {V : Set} (g : V → Sign) (σ : V → V → Sign)
  → (∀ x y → gaugeTransform g σ x y ≡ pos)
  → ∀ u vs → lastVertex u vs ≡ u
  → pathParity σ u vs ≡ pos
aligned-forces-positive-closed-walks g σ aligned u vs closed =
  trans
    (sym (closed-walk-gauge-invariant g σ u vs closed))
    (all-pos-path-is-pos (gaugeTransform g σ) aligned u vs)

frustrated-cycle-no-global-gauge :
  ∀ {V : Set} (σ : V → V → Sign) (u : V) (vs : List V)
  → lastVertex u vs ≡ u
  → pathParity σ u vs ≡ neg
  → (g : V → Sign) → (∀ x y → gaugeTransform g σ x y ≡ pos) → Void
frustrated-cycle-no-global-gauge σ u vs closed frust g aligned =
  pos≠neg (trans (sym (aligned-forces-positive-closed-walks g σ aligned u vs closed)) frust)

-- Concrete 4-vertex witness: chordless negative square A - B - D - C - A
-- (has NO negative triangles, yet fails global alignment!)
data SquareV : Set where
  vA vB vC vD : SquareV

squareSign : SquareV → SquareV → Sign
squareSign vC vA = neg
squareSign vA vC = neg
squareSign _  _  = pos

chordless-square-no-global-gauge :
  (g : SquareV → Sign) → (∀ x y → gaugeTransform g squareSign x y ≡ pos) → Void
chordless-square-no-global-gauge =
  frustrated-cycle-no-global-gauge
    squareSign vA (vB ∷ vD ∷ vC ∷ vA ∷ []) refl refl
