{-# OPTIONS --safe --without-K #-}

-- Two orders of comparison of a section with the one issued at its
-- seed. Both interpretations use the same two index values and all
-- monotone raw operations of each arity.
module Wall1.ReturnModel where

open import Wall1.ReturnSyntax
open import Wall1.TransportAnchor using (pi; lam; app; sigma; pair; fst; snd)
open import Agda.Builtin.Bool using (Bool; true; false) public
open import Agda.Builtin.Equality using (_≡_; refl) public
open import LawV2.SelfContainmentGenerativity public using
  (⊥; ⊤; tt; ¬_; _×_; _,_; cong; sym; trans; subst)

infix 4 _≤_ _≤s_
data _≤_ : Bool → Bool → Set where
  low : ∀ {b} → false ≤ b
  high : true ≤ true

self : ∀ b → b ≤ b
self false = low
self true = high

top : ∀ b → b ≤ true
top false = low
top true = high

data _≤s_ : List Bool → List Bool → Set where
  none : [] ≤s []
  cons : ∀ {x y xs ys} → x ≤ y → xs ≤s ys → (x ∷ xs) ≤s (y ∷ ys)

record Op : Set where
  constructor op
  field
    run : List Bool → Bool
    mono : ∀ {as bs} → as ≤s bs → run as ≤ run bs
open Op public

World = Nat → Op
Env = Nat → Bool

base : Env
base _ = false

tail : Env → Env
tail ρ i = ρ (suc i)

-- At the point both interpretations return b. At the other argument
-- basic and toSeed use the greatest possible value. Others use the least
-- value consistent with monotonicity in the argument.
step : Policy → Bool → Bool → Bool
step basic b true = true
step toSeed b true = true
step _ b _ = b

beta : ∀ p b → step p b false ≡ b
beta basic _ = refl
beta fromSeed _ = refl
beta toSeed _ = refl
beta paired _ = refl
beta direct _ = refl

grows : ∀ p {a b t u} → a ≤ b → t ≤ u → step p a t ≤ step p b u
grows toSeed {a} h (low {true}) = top a
grows toSeed h (low {false}) = h
grows toSeed h high = high
grows basic {a} h (low {true}) = top a
grows basic h (low {false}) = h
grows basic h high = high
grows fromSeed h k = h
grows paired h k = h
grows direct h k = h

-- Exhaustion within this restricted class of *uniform* binary tables.
-- Once the point column is fixed, only the entry (false,true) is free.
module Uniform (f : Bool → Bool → Bool)
               (point-law : ∀ b → f b false ≡ b)
               (monotone : ∀ {a b x y} → a ≤ b → x ≤ y → f a x ≤ f b y) where
  choice : Policy
  choice with f false true
  ... | false = fromSeed
  ... | true = toSeed

  greatest : f true true ≡ true
  greatest = above (subst (λ a → a ≤ f true true) (point-law true)
                   (monotone high (low {true})))
    where
    above : ∀ {a} → true ≤ a → a ≡ true
    above high = refl

  exact : ∀ b x → f b x ≡ step choice b x
  exact b false = trans (point-law b) (sym (beta choice b))
  exact false true with f false true
  ... | false = refl
  ... | true = refl
  exact true true with f false true
  ... | false = greatest
  ... | true = greatest

-- In the separation models false is the empty code. For the two
-- positive controls both codes have the same two-element decoding.
-- Universe levels and Unit are all interpreted by the full code.
El : Policy → Bool → Set
El basic false = ⊥
El fromSeed false = ⊥
El toSeed false = ⊥
El _ _ = ⊤

full : ∀ p → El p true
full basic = tt
full fromSeed = tt
full toSeed = tt
full paired = tt
full direct = tt

up : ∀ p {a b} → a ≤ b → El p a → El p b
up p high h = h
up p (low {false}) h = h
up p (low {true}) h = full p

module Eval (p : Policy) where
  mutual
    val : World → Env → Expr → Bool
    val μ ρ (sort _) = true
    val μ ρ unit-type = true
    val μ ρ point = false
    val μ ρ (local i) = ρ i
    val μ ρ (meta i as) = run (μ i) (vals μ ρ as)
    val μ ρ (elim _ b t) = step p (val μ ρ b) (val μ ρ t)
    -- Unused constructors have no rule in Der.
    val μ ρ _ = false

    vals : World → Env → List Expr → List Bool
    vals μ ρ [] = []
    vals μ ρ (a ∷ as) = val μ ρ a ∷ vals μ ρ as

  mutual
    rise : ∀ μ {ρ τ} → (∀ i → ρ i ≤ τ i) → ∀ e → val μ ρ e ≤ val μ τ e
    rise μ h (local i) = h i
    rise μ h (meta i as) = mono (μ i) (rises μ h as)
    rise μ h (elim A b t) = grows p (rise μ h b) (rise μ h t)
    rise μ h (sort _) = high
    rise μ h unit-type = high
    rise μ h point = low
    rise μ h (pi _ _) = low
    rise μ h (lam _ _) = low
    rise μ h (app _ _) = low
    rise μ h (sigma _ _) = low
    rise μ h (pair _ _ _) = low
    rise μ h (fst _) = low
    rise μ h (snd _) = low

    rises : ∀ μ {ρ τ} → (∀ i → ρ i ≤ τ i) → ∀ es → vals μ ρ es ≤s vals μ τ es
    rises μ h [] = none
    rises μ h (a ∷ as) = cons (rise μ h a) (rises μ h as)

  grow : ∀ μ ρ D {x y} → x ≤ y → val μ (push x ρ) D ≤ val μ (push y ρ) D
  grow μ ρ D h = rise μ (λ { zero → h ; (suc i) → self (ρ i) }) D

  private
    load-up : ∀ {ρ τ xs ys} → (∀ i → ρ i ≤ τ i) → xs ≤s ys →
              ∀ i → load ρ xs i ≤ load τ ys i
    load-up h none i = h i
    load-up {ρ} {τ} h (cons {x} {y} u us) =
      load-up {push x ρ} {push y τ} (λ { zero → u ; (suc i) → h i }) us

  -- A typed cut will need not just a correct result on valid tuples
  -- but another *total monotone* operation for the next cut.
  body : World → Expr → Op
  body μ e = op (λ vs → val μ (load base vs) e)
    (λ h → rise μ (load-up {base} {base} (λ _ → low) h) e)

  pull : World → Images → World
  pull μ σ i = body μ (σ i)
