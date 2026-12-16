{-# OPTIONS --safe --without-K #-}

-- The fragment with a Unit constructor, an open z : Unit, and n
-- independent structural premises S_i : [Unit , Unit] Unit.
-- false and true are metatheoretic names for the two OPEN endpoints.
-- No object Bool, object function, or inequality proof in Unit is used.
module Wall1.ContextualSeeds where

open import Agda.Primitive using (Level)
open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import LawV2.SelfContainmentGenerativity
  using (¬_; tt; _,_; _×_; Fin; fzero; fsuc; sym; trans; cong; Injective)
open import Wall1.OrbitControl using
  (Env; lookup; Table; node; leaf; tabulate; computes; value; table-separated;
   probe; reading; Service; no-fixed-store; toggle)
open import Wall1.OrbitDebt using (Triple; save)

data Seed (n : Nat) : Set where
  end : Bool → Seed n
  ask : Fin n → Seed n → Seed n → Seed n

-- Interpreting the OPEN expression is a separate, stronger contract.
-- These algebras belong to the metatheory, not the registered kernel.
record Algebra (n : Nat) (ℓ : Level) : Set (Agda.Primitive.lsuc ℓ) where
  field
    A : Set ℓ
    mark : Bool → A
    op : Fin n → A → A → A

  fold : Seed n → A
  fold (end b) = mark b
  fold (ask i u v) = op i (fold u) (fold v)

open Algebra

choose : {A : Set} → Bool → A → A → A
choose false a _ = a
choose true _ b = b

projections : ∀ {n} → Env n → Algebra n Agda.Primitive.lzero
projections {n} x = record
  { A = Bool ; mark = λ b → b ; op = λ i → choose (lookup {n} i x) }

result : ∀ {n} → Seed n → Env n → Bool
result t x = fold (projections x) t

-- Give just the first premise its structural projection. Every later
-- occurrence is renamed down by one. Multiple occurrences share a choice.
plug : ∀ {n} → Bool → Seed (suc n) → Seed n
plug b (end a) = end a
plug b (ask fzero u v) = choose b (plug b u) (plug b v)
plug b (ask (fsuc i) u v) = ask i (plug b u) (plug b v)

step : ∀ {n} b (t : Seed (suc n)) x → result (plug b t) x ≡ result t (b , x)
step b (end a) x = refl
step false (ask fzero u v) x = step false u x
step true (ask fzero u v) x = step true v x
step b (ask (fsuc i) u v) x rewrite step b u x | step b v x = refl

-- A table can be presented as an open seed, including under a list
-- of renamed premises. No abstraction over a command is needed.
plant : ∀ {n m} → (Fin n → Fin m) → Table n → Seed m
plant ρ (leaf b) = end b
plant ρ (node l r) =
  ask (ρ fzero) (plant (λ i → ρ (fsuc i)) l) (plant (λ i → ρ (fsuc i)) r)

grows : ∀ {n m} (ρ : Fin n → Fin m) (t : Table n) x y →
        (∀ i → lookup (ρ i) y ≡ lookup i x) → result (plant ρ t) y ≡ value t x
grows ρ (leaf b) tt y h = refl
grows ρ (node l r) (false , x) y h rewrite h fzero =
  grows (λ i → ρ (fsuc i)) l x y (λ i → h (fsuc i))
grows ρ (node l r) (true , x) y h rewrite h fzero =
  grows (λ i → ρ (fsuc i)) r x y (λ i → h (fsuc i))

issue : ∀ {n} → Table n → Seed n
issue = plant (λ i → i)

works : ∀ {n} (t : Table n) x → result (issue t) x ≡ value t x
works t x = grows (λ i → i) t x x (λ i → refl)

covers : ∀ {n} (f : Env n → Bool) x → result (issue (tabulate f)) x ≡ f x
covers f x = trans (works (tabulate f) x) (computes f x)

-- The largest equality stable under just those single steps and
-- reflecting the observed endpoint at arity zero. No action on
-- arbitrary codes, no readout map, no global compiler in the premise.
infix 4 _≈_
_≈_ : ∀ {n} → Seed n → Seed n → Set
p ≈ q = ∀ x → result p x ≡ result q x

stable : ∀ {n} {p q : Seed (suc n)} → p ≈ q → ∀ b → plug b p ≈ plug b q
stable {p = p} {q} h b x = trans (step b p x) (trans (h (b , x)) (sym (step b q x)))

adequate : ∀ {b c} → end {zero} b ≈ end c → b ≡ c
adequate h = h tt

table-ext : ∀ {n} (s t : Table n) → (∀ x → value s x ≡ value t x) → s ≡ t
table-ext {n} s t h = table-separated n s t
  (λ x → cong (λ b → Triple.b (toggle b (save probe))) (h x))

module Cut (R : ∀ {n} → Seed n → Seed n → Set)
           (reflects : ∀ {b c} → R {zero} (end b) (end c) → b ≡ c)
           (residual : ∀ {n} {p q : Seed (suc n)} → R p q →
                       ∀ b → R (plug b p) (plug b q)) where

  largest : ∀ {n} (p q : Seed n) → R p q → p ≈ q
  largest {zero} (end a) (end b) r tt = reflects r
  largest {suc n} p q r (b , x) = trans (sym (step b p x))
    (trans (largest (plug b p) (plug b q) (residual r b) x) (step b q x))

  separates : ∀ {n} (s t : Table n) → R (issue s) (issue t) → s ≡ t
  separates {n} s t r = table-ext s t
    (λ x → trans (sym (works s x)) (trans (largest (issue s) (issue t) r x) (works t x)))

-- Conversely the exact quotient is implemented by ordinary tables.
pack : ∀ {n} → Seed n → Table n
pack t = tabulate (result t)

exact : ∀ {n} (p q : Seed n) → p ≈ q → pack p ≡ pack q
exact {n} p q h = table-ext (pack p) (pack q)
  (λ x → trans (computes (result p) x) (trans (h x) (sym (computes (result q) x))))

faithful : ∀ {n} (p q : Seed n) → pack p ≡ pack q → p ≈ q
faithful p q e x = trans (sym (computes (result p) x))
  (trans (cong (λ t → value t x) e) (computes (result q) x))

-- With an executable one-place service we can reuse the earlier exact
-- lower bound directly. The return to a smaller code is crucial.
module Delivery (C : Nat → Set) (send : ∀ {n} → Seed n → C n)
                (take : ∀ {n} → Bool → C (suc n) → C n)
                (read : C zero → Bool)
                (beta : ∀ b → read (send (end b)) ≡ b)
                (next : ∀ {n} b (p : Seed (suc n)) → take b (send p) ≡ send (plug b p)) where
  run : ∀ {n} → C n → Env n → Bool
  run {zero} c tt = read c
  run {suc n} c (b , x) = run (take b c) x

  correct : ∀ {n} (p : Seed n) x → run (send p) x ≡ result p x
  correct {zero} (end a) tt = beta a
  correct {suc n} p (b , x) = trans (cong (λ c → run c x) (next b p))
    (trans (correct (plug b p) x) (step b p x))

  service : ∀ n → Service n (C n)
  service n = record
    { send = λ t → send (issue t)
    ; run = λ c → λ { (x , i) → Triple.b (toggle (run c x) (save i)) }
    ; law = λ t → λ { (x , i) →
        trans (cong (λ b → Triple.b (toggle b (save i)))
                    (trans (correct (issue t) x) (works t x))) (sym (reading t x i)) } }

  unbounded : ∀ n (code : C n → Fin n) → Injective code → LawV2.SelfContainmentGenerativity.⊥
  unbounded n code inj = no-fixed-store code inj (service n)

branch : ∀ {n} → Bool → Table (suc n) → Table n
branch false (node s t) = s
branch true  (node s t) = t

packed-step : ∀ {n} b (p : Seed (suc n)) → branch b (pack p) ≡ pack (plug b p)
packed-step {n} b p = table-ext _ _ (λ x → trans (choose-row b x)
  (trans (sym (step b p x)) (sym (computes (result (plug b p)) x))))
  where
  choose-row : ∀ a (x : Env n) → value (branch a (pack p)) x ≡ result p (a , x)
  choose-row false x = computes (λ y → result p (false , y)) x
  choose-row true  x = computes (λ y → result p (true , y)) x

module Tables = Delivery Table pack branch (λ t → value t tt) (λ b → refl) packed-step

-- Return z regardless of the arguments. This single extra substitution
-- separates expressions that projections alone identify.
module Constant where
  u v : Seed 1
  u = end false
  v = ask fzero u u

  agree : u ≈ v
  agree (false , tt) = refl
  agree (true  , tt) = refl

  collision : pack u ≡ pack v
  collision = exact u v agree

  always-z : Algebra 1 Agda.Primitive.lzero
  always-z = record { A = Bool ; mark = λ b → b ; op = λ _ _ _ → true }

  different : ¬ (fold always-z u ≡ fold always-z v)
  different ()

  lost : (read : Table 1 → Bool) → ¬ (∀ t → read (pack t) ≡ fold always-z t)
  lost read ok = different (trans (sym (ok u)) (trans (cong read collision) (ok v)))

-- Generic reuse. A fresh neutral application stays a node.
generic : ∀ n → Algebra n Agda.Primitive.lzero
generic n = record { A = Seed n ; mark = end ; op = ask }

identity : ∀ {n} (t : Seed n) → fold (generic n) t ≡ t
identity (end b) = refl
identity (ask i l r) rewrite identity l | identity r = refl

-- Representation at all target levels. For necessity it suffices that
-- the open generic result can itself be requested.
module Generic {n} {C : Set} (send : Seed n → C) where
  recover : (read : C → Seed n) → (∀ t → read (send t) ≡ fold (generic n) t) →
            ∀ t → read (send t) ≡ t
  recover read h t = trans (h t) (identity t)

  replay : (read : C → Seed n) → (∀ t → read (send t) ≡ t) →
           ∀ {ℓ} (B : Algebra n ℓ) t → fold B (read (send t)) ≡ fold B t
  replay read h B t rewrite h t = refl

  separates : (read : C → Seed n) → (∀ t → read (send t) ≡ t) → Injective send
  separates read h {p} {q} eq = trans (sym (h p)) (trans (cong read eq) (h q))

-- Stronger uniqueness, even on unused codes, for an interpreter natural
-- under homomorphisms. Fold from the generic algebra is one such map.
module Natural {n} {C : Set}
       (read : ∀ {ℓ} (B : Algebra n ℓ) → C → A B)
       (map : ∀ {k ℓ} (B : Algebra n k) (D : Algebra n ℓ) (h : A B → A D) →
              (∀ b → h (mark B b) ≡ mark D b) →
              (∀ i u v → h (op B i u v) ≡ op D i (h u) (h v)) →
              ∀ c → h (read B c) ≡ read D c) where
  tree : C → Seed n
  tree = read (generic n)

  factors : ∀ {ℓ} (B : Algebra n ℓ) c → fold B (tree c) ≡ read B c
  factors B = map (generic n) B (fold B) (λ _ → refl) (λ _ _ _ → refl)

  unique : ∀ (other : C → Seed n) → (∀ c → fold (generic n) (other c) ≡ tree c) →
           ∀ c → other c ≡ tree c
  unique other h c = trans (sym (identity (other c))) (h c)
