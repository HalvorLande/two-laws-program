{-# OPTIONS --safe --without-K #-}

module Wall1.FoundingSubstitution where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import LawV2.SelfContainmentGenerativity
  using (¬_; Fin; fzero; fsuc; cong; trans; sym; subst)
open import Wall1.EssentialUse using (module B3)
open B3
open import Wall1.FirstStep using (Response; use-forces-contraction)
import Wall1.Founding as Root

-- The actual B3 question with just its four permissions. The context
-- Δ has f : (x : owner) → P x, b : P point, P : owner → U₀.
client : Posed Support
client = pose (λ s → s)

Δ : List Tm
Δ = Posed.Δ client

fiber : Tm
fiber = app (v 2) point

side : Bool → Tm
side false = v 1
side true = app (v 0) point

typed : ∀ b → Has Support Δ (side b) fiber
typed false = Posed.rhs client
typed true = Posed.lhs client

different : ¬ (side false ≡ side true)
different ()

-- Invert the typing rules, including possible nested applications.
-- This classification does not impose beta or a conversion rule.
private
  data Shape : Tm → Tm → Set where
    type : ∀ {t i} → Shape t (U i)
    argument : Shape point owner
    family : Shape (v 2) (pi (U 0))
    section : Shape (v 0) (rename suc (Posed.M client))
    datum : ∀ b → Shape (side b) fiber

  shape : ∀ {allow t A} → Has allow Δ t A → Shape t A
  shape owner-kind = type
  shape atom = argument
  shape sort = type
  shape (prod _ _) = type
  shape (var here) = section
  shape (var (there here)) = datum false
  shape (var (there (there here))) = family
  shape (var (there (there (there ()))))
  shape (elim _ _ f a) with shape f | shape a
  ... | family | argument = type
  ... | section | argument = datum true

only-point : ∀ {allow t} → Has allow Δ t owner → t ≡ point
only-point h with shape h
... | argument = refl

two-sides : ∀ {allow t} → Has allow Δ t fiber → Σ Bool (λ b → t ≡ side b)
two-sides h with shape h
... | datum b = b , refl

private
  only-family : ∀ {t} → Has Support Δ t (pi (U 0)) → t ≡ v 2
  only-family h with shape h
  ... | family = refl

  only-section : ∀ {t} → Has Support Δ t (rename suc (Posed.M client)) → t ≡ v 0
  only-section h with shape h
  ... | section = refl

-- Simultaneous context substitutions into Δ. Each declared variable
-- receives a well-typed term at its substituted type. Nothing is
-- required of out-of-scope indices of the raw Nat → Tm map.
Typed : List Tm → (Nat → Tm) → Set
Typed Γ σ = ∀ {i A} → Lookup Γ i A → Has Support Δ (σ i) (sub σ A)

replace : Bool → Nat → Tm
replace b 0 = v 0
replace b 1 = side b
replace b (suc (suc i)) = v (suc (suc i))

allowed : ∀ b → Typed Δ (replace b)
allowed b here = var here
allowed b (there here) = typed b
allowed b (there (there here)) = var (there (there here))
allowed b (there (there (there ())))

-- Exactly two endomorphisms up to agreement at the three declarations.
-- Both fix f and P. Only the image of b can change.
classify : ∀ {σ} → Typed Δ σ →
           Σ Bool (λ b → ∀ {i A} → Lookup Δ i A → σ i ≡ replace b i)
classify {σ} h = result
  where
  fam : σ 2 ≡ v 2
  fam = only-family (h (there (there here)))

  sec : σ 0 ≡ v 0
  sec = only-section (subst (λ t → Has Support Δ (σ 0) (pi (app (rename suc t) (v 0))))
                           fam (h here))

  value : Has Support Δ (σ 1) fiber
  value = subst (λ t → Has Support Δ (σ 1) (app t point)) fam (h (there here))

  result : Σ Bool (λ b → ∀ {i A} → Lookup Δ i A → σ i ≡ replace b i)
  result with two-sides value
  ... | b , eq = b , λ { here → sec
                        ; (there here) → eq
                        ; (there (there here)) → fam
                        ; (there (there (there ()))) }

-- Structural iteration within the original question cannot even
-- implement a nontrivial reversible exchange of the two raw spellings.
idempotent : ∀ {σ} → Typed Δ σ → ∀ {i A} → Lookup Δ i A → sub σ (σ i) ≡ σ i
idempotent {σ} h k with classify h
... | b , eq = trans (cong (sub σ) (eq k)) (step b eq k)
  where
  step : ∀ b → (∀ {i A} → Lookup Δ i A → σ i ≡ replace b i) →
         ∀ {i A} → Lookup Δ i A → sub σ (replace b i) ≡ σ i
  step b e here = refl
  step false e (there here) = refl
  step true e (there here) =
    trans (cong (λ t → app t point) (e here)) (sym (e (there here)))
  step b e (there (there here)) = refl
  step b e (there (there (there ())))

-- Extra coordinates require extra declarations. Here each new entry
-- has the same type P point, with the de Bruijn address of P shifted.
Copies : Nat → List Tm
Copies zero = Δ
Copies (suc n) = app (v (n + 2)) point ∷ Copies n

family-at : ∀ n → Lookup (Copies n) (n + 2) (pi (U 0))
family-at zero = there (there here)
family-at (suc n) = there (family-at n)

formed : ∀ n → Has Support (Copies n) (app (v (n + 2)) point) (U 0)
formed n = elim a₁ sort (var (family-at n)) atom

private
  -- Substitution after weakening, including below owner binders.
  commute : ∀ ρ σ τ → (∀ i → σ (ρ i) ≡ τ i) →
            ∀ t → sub σ (rename ρ t) ≡ sub τ t
  commute ρ σ τ e owner = refl
  commute ρ σ τ e point = refl
  commute ρ σ τ e (U _) = refl
  commute ρ σ τ e (v i) = e i
  commute ρ σ τ e (pi t) =
    cong pi (commute (keep ρ) (lift σ) (lift τ)
      (λ { zero → refl ; (suc i) → cong (rename suc) (e i) }) t)
  commute ρ σ τ e (app f a) rewrite commute ρ σ τ e f | commute ρ σ τ e a = refl

  tail : (Nat → Tm) → Nat → Tm
  tail σ i = σ (suc i)

  drop : ∀ n {σ} → Typed (Copies (suc n)) σ → Typed (Copies n) (tail σ)
  drop n {σ} h {i} {A} k =
    subst (Has Support Δ (σ (suc i))) (commute suc σ (tail σ) (λ _ → refl) A) (h (there k))

  fixed : ∀ n {σ} → Typed (Copies n) σ → σ (n + 2) ≡ v 2
  fixed zero h = only-family (h (there (there here)))
  fixed (suc n) h = fixed n (drop n h)

  head : ∀ n {σ} → Typed (Copies (suc n)) σ → Has Support Δ (σ 0) fiber
  head n {σ} h = subst (λ t → Has Support Δ (σ 0) (app t point))
                       (fixed (suc n) h) (h here)

  extend : ∀ n {σ} → Typed (Copies n) (tail σ) → Has Support Δ (σ 0) fiber →
           Typed (Copies (suc n)) σ
  extend n {σ} h u here = subst (λ t → Has Support Δ (σ 0) (app t point))
                                (sym (fixed n h)) u
  extend n {σ} h u (there {n = i} {A = A} k) =
    subst (Has Support Δ (σ (suc i))) (sym (commute suc σ (tail σ) (λ _ → refl) A)) (h k)

-- Every tuple of raw choices is legal, independently of the image
-- chosen for the original b. Repeated occurrences of one variable
-- always use the same entry of this simultaneous substitution.
assign : ∀ {n} → (Fin n → Bool) → Bool → Nat → Tm
assign {zero} bits b = replace b
assign {suc n} bits b zero = side (bits fzero)
assign {suc n} bits b (suc i) = assign (λ j → bits (fsuc j)) b i

independent : ∀ {n} (bits : Fin n → Bool) b → Typed (Copies n) (assign bits b)
independent {zero} bits b = allowed b
independent {suc n} bits b = extend n {assign bits b}
  (independent (λ j → bits (fsuc j)) b) (typed (bits fzero))

index : ∀ {n} → Fin n → Nat
index fzero = zero
index (fsuc j) = suc (index j)

select : ∀ {n} (bits : Fin n → Bool) b i →
         sub (assign bits b) (v (index i)) ≡ side (bits i)
select bits b fzero = refl
select bits b (fsuc i) = select (λ j → bits (fsuc j)) b i

-- Exhaustiveness holds for every typed simultaneous substitution,
-- not just the displayed witnesses.
all-maps : ∀ n {σ} → Typed (Copies n) σ →
           Σ (Fin n → Bool) (λ bits → Σ Bool (λ b →
             ∀ {i A} → Lookup (Copies n) i A → σ i ≡ assign bits b i))
all-maps zero h = (λ ()) , classify h
all-maps (suc n) h with two-sides (head n h) | all-maps n (drop n h)
... | a , first | bits , b , rest =
  (λ { fzero → a ; (fsuc i) → bits i }) , b ,
  (λ { here → first ; (there k) → rest k })

-- Interpret just the two classified outputs in the external semantics
-- of FirstStep. No assumption on owner cardinality is needed. The f in
-- a posed question is initially open, hence beta is a separate premise.
module Reading {A : Set} {a : A} (P : A → Set) (b : P a) (f : ∀ x → P x) where
  value : ∀ {t} → Has Support Δ t fiber → P a
  value h with shape h
  ... | datum false = b
  ... | datum true = f a

  erase : f a ≡ b → ∀ {t} (u : Has Support Δ t fiber) → value u ≡ b
  erase beta u with shape u
  ... | datum false = refl
  ... | datum true = beta

  necessary : (∀ {s t} (u : Has Support Δ s fiber) (w : Has Support Δ t fiber) →
                 value u ≡ value w) → f a ≡ b
  necessary same = same (typed true) (typed false)

-- Each extra variable has the prescribed type after any legal
-- substitution. Pointwise agreement does not use function extensionality.
slot : ∀ {n σ} → Typed (Copies n) σ → (i : Fin n) →
       Has Support Δ (sub σ (v (index i))) fiber
slot {suc n} h fzero = head n h
slot {suc n} h (fsuc i) = slot (drop n h) i

module Linked {A : Set} {a : A} (R : Response A a) (P : A → Set) (b : P a) where
  open Reading P b (Response.use R P b) public using (value)

  collapse : ∀ {t} (u : Has Support Δ t fiber) → value u ≡ b
  collapse = Reading.erase P b (Response.use R P b) (Response.compute R P b)

  no-choice : ∀ {n σ τ} (s : Typed (Copies n) σ) (t : Typed (Copies n) τ) i →
              value (slot s i) ≡ value (slot t i)
  no-choice s t i = trans (collapse (slot s i)) (sym (collapse (slot t i)))

-- Even separate linked implementations agree on the same family and
-- datum at every owner element, propositionally and pointwise.
unique-use : ∀ {A : Set} {a : A} (R S : Response A a) P b x →
             Response.use R P b x ≡ Response.use S P b x
unique-use {a = a} R S P b x = along x (use-forces-contraction (Response.use R) x)
  where
  along : ∀ y → a ≡ y → Response.use R P b y ≡ Response.use S P b y
  along .a refl = trans (Response.compute R P b) (sym (Response.compute S P b))

-- Two boundaries on the actual one-point owner. With P constantly
-- Bool, an unlinked section can distinguish the spellings. With the
-- linked repair, varying b itself transmits any externally given bits.
-- Neither example adds a Boolean constant to B3.
module Boundary where
  P : Root.C → Set
  P _ = Bool

  module Open = Reading {a = Root.point} P false (λ _ → true)

  separates : ¬ (Open.value (typed false) ≡ Open.value (typed true))
  separates ()

  supplied : ∀ {n} (input : Fin n → Bool) i →
             Response.use Root.repair P (input i) Root.point ≡ input i
  supplied input i = Response.compute Root.repair P (input i)
