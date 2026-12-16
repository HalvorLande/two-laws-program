{-# OPTIONS --safe --without-K #-}

module Wall1.ConsumerAction where

-- Keep the same ambient semantics as ConsumerModel. First restrict each
-- carrier to have exactly one designated value. This restriction is
-- closed under dependent context extension and contextual evaluation.
open import Wall1.ConsumerModel
open Obj
open Map
open Tm
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Agda.Builtin.Unit using (tt)
open import LawV2.SelfContainmentGenerativity using (⊥)

private variable Γ Δ : Obj

record Single (A : Obj) : Set where
  constructor singleton
  field
    base : El A
    ok : Good A base
    only : ∀ a → Good A a → a ≡ base
open Single

pointed : Single U
pointed = singleton false tt λ { false _ → refl ; true () }

terminal : Single Top
terminal = singleton tt tt λ _ _ → refl

context : {A : Ty Γ} → Single Γ → (∀ g → Single (A g)) → Single (Sum Γ A)
context {Γ} {A} p f = singleton (base p , base (f (base p)))
  (ok p , ok (f (base p))) one
  where
  one : ∀ z → Good (Sum Γ A) z → z ≡ (base p , base (f (base p)))
  one (g , a) (h , k) with only p g h
  ... | refl rewrite only (f (base p)) a k = refl

-- The code families for ONE selected operation need no new objects.
-- The operation is indexed by the method, with all earlier parameters
-- fixed. A successful implementation must transmit that information
-- across any cut hiding the method, since the point reads it back.
module Action {Γ : Obj} (P : Ty (Ext Γ)) where
  CodeAt : Ty Γ
  CodeAt g = P (g , false)

  allowed : (∀ z → Single (P z)) → ∀ g → Single (CodeAt g)
  allowed h g = h (g , false)

  evaluate : ∀ g → El (CodeAt g) → (x : Bool) → El (P (g , x))
  evaluate g m false = m
  evaluate g m true = default (P (g , true))

  call : (f : Map Δ Γ) → Tm Δ (pull f CodeAt) → (x : Tm Δ (λ _ → U)) →
    Tm Δ (λ d → P (run f d , val x d))
  call {Δ} f m x = term (λ d → evaluate (run f d) (val m d) (val x d)) valid-at
    where
    legal : ∀ g a → Good (CodeAt g) a → ∀ u → Good U u →
            Good (P (g , u)) (evaluate g a u)
    legal g a ha false h = ha
    legal g a ha true ()
    valid-at : ∀ d → Good Δ d →
      Good (P (run f d , val x d)) (evaluate (run f d) (val m d) (val x d))
    valid-at d h = legal _ _ (valid m d h) _ (valid x d h)

  stable : {Θ : Obj} (f : Map Δ Γ) (m : Tm Δ (pull f CodeAt))
           (x : Tm Δ (λ _ → U)) (k : Map Θ Δ) (t : El Θ) →
    val (sub k (call f m x)) t ≡ val (call (compose f k) (sub k m) (sub k x)) t
  stable f m x k t = refl

  compute : (f : Map Δ Γ) (m : Tm Δ (pull f CodeAt)) (d : El Δ) →
    val (call f m (term (λ _ → false) (λ _ _ → tt))) d ≡ val m d
  compute f m d = refl

  -- Passing to the larger model merely packages the very same answers.
  agree : (m : Tm Γ CodeAt) (g : El Γ) (x : Bool) →
    val (Product.open-at {Γ} P (Product.Use {Γ} P m)) (g , x) ≡ evaluate g (val m g) x
  agree m g false = refl
  agree m g true = refl

  -- Pointwise lower bound for any alternative, including codes with
  -- duplicates or unused values. It relies only on the constructor law.
  module Bound (g : El Γ) (C : Set) (send : El (CodeAt g) → C)
               (run-at : C → (x : Bool) → El (P (g , x)))
               (law : ∀ m → run-at (send m) false ≡ m) where
    recover : C → El (CodeAt g)
    recover c = run-at c false

    retract : ∀ m → recover (send m) ≡ m
    retract = law

    inject : ∀ a b → send a ≡ send b → a ≡ b
    inject a b h = cancel (law a) h (law b)
      where
      cancel : ∀ {c d} → recover c ≡ a → c ≡ d → recover d ≡ b → a ≡ b
      cancel refl refl refl = refl

-- Just TWO sections would already defeat the restricted model. Both
-- satisfy the same constructor equation. The two sections are themselves
-- maps preserving the distinguished value. No enumeration is involved.
constant : Map U U
constant = map (λ _ → false) (λ _ _ → tt)

module Two (E : Obj) (p : Single E) (app : El E → Bool → Bool) where
  same : (a b : Map Top E) → run a tt ≡ run b tt
  same a b = common (only p _ (good a tt tt)) (only p _ (good b tt tt))
    where
    common : ∀ {x y} → x ≡ base p → y ≡ base p → x ≡ y
    common refl refl = refl

  impossible : (a b : Map Top E) →
    (∀ u → app (run a tt) u ≡ run constant u) →
    (∀ u → app (run b tt) u ≡ run (identity {U}) u) → ⊥
  impossible a b c d = clash (same a b) (c true) (d true)
    where
    clash : ∀ {x y} → x ≡ y → app x true ≡ false → app y true ≡ true → ⊥
    clash refl h k = diff h k
      where
      diff : ∀ {b} → b ≡ false → b ≡ true → ⊥
      diff refl ()

-- In the larger model one can use Pair U U, with two designated codes.
bit : Bool → Map Top (Pair U U)
bit b = map (λ _ → false , b) (λ _ _ → tt)

read-bit : El (Pair U U) → Bool → Bool
read-bit c false = fst c
read-bit c true = snd c

zero-law : ∀ u → read-bit (run (bit false) tt) u ≡ run constant u
zero-law false = refl
zero-law true = refl

one-law : ∀ u → read-bit (run (bit true) tt) u ≡ run (identity {U}) u
one-law false = refl
one-law true = refl

-- A stronger invariance demand would eliminate *both* positive default
-- models. Here is one explicit family automorphism, over the input,
-- preserving the point method, with no fixed section. Its availability
-- as a semantic map says nothing about its public definability.
twist : Bool → Bool → Bool
twist false y = y
twist true false = true
twist true true = false

Total : Obj
Total = Sum U (λ _ → U)

change : Map Total Total
change = map (λ z → fst z , twist (fst z) (snd z)) preserves
  where
  preserves : ∀ z → Good Total z → Good Total (fst z , twist (fst z) (snd z))
  preserves (false , y) h = h
  preserves (true , y) (() , _)

inverse : ∀ z → run change (run change z) ≡ z
inverse (false , y) = refl
inverse (true , false) = refl
inverse (true , true) = refl

at-point : ∀ m → run change (false , m) ≡ (false , m)
at-point m = refl

fixed-only-at-point : ∀ x y → twist x y ≡ y → x ≡ false
fixed-only-at-point false y _ = refl
fixed-only-at-point true false ()
fixed-only-at-point true true ()

-- Exact boundary for this one test, with a positive solution for every
-- argument that passes it. The method and input may both be open.
module Invariance (x : Tm Δ (λ _ → U)) where
  Fixed : Tm Δ (λ _ → U) → Set
  Fixed y = ∀ d → twist (val x d) (val y d) ≡ val y d

  necessary : (y : Tm Δ (λ _ → U)) → Fixed y → ∀ d → val x d ≡ false
  necessary y h d = fixed-only-at-point _ _ (h d)

  sufficient : (∀ d → val x d ≡ false) → (m : Tm Δ (λ _ → U)) → Fixed m
  sufficient h m d rewrite h d = refl

no-invariant : (y : Tm U (λ _ → U)) →
  Invariance.Fixed {U} (term (λ u → u) (λ _ h → h)) y → ⊥
no-invariant y h with Invariance.necessary {U} (term (λ u → u) (λ _ p → p)) y h true
... | ()
