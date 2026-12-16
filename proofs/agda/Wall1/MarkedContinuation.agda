{-# OPTIONS --safe --without-K #-}

module Wall1.MarkedContinuation where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero)
open import LawV2.SelfContainmentGenerativity
  using (¬_; _×_; _,_; sym; trans; cong; subst)
open _×_ using (proj₁; proj₂)
open import Wall1.OpenNormalization using
  (Term; star; z; R; _≈_; beta; same; back; join; identical; sound
  ; Sub; images; image; sub; along; compose; composes; identity; close)

-- RCS-1, experiments/pen-replacement-sharing/src/main.rs, client,
-- continue_computation and execute. This is a model of the computation
-- consumer AFTER authentication and support checks. We reason about
-- the output equations. We do not verify the Rust checker, wire format,
-- transport receipts or the public availability of substitutions.
--
-- For the mixed Sigma client a literal pair with literal lambda as
-- second component triggers snd(b)(fst(b)). Otherwise the branch uses
-- fst(b). A wrapper denotes the same second function below but fails
-- the literal syntax test. No wrapping rule is added to the grammar.
data Spelling : Set where
  literal wrapped : Spelling

-- Raw reference equality comes first. Whatever the full schema type,
-- distinct results of the branch test already preclude exact matching.
module Reference {Schema : Set} (shape : Schema → Spelling) where
  matches : Schema → Schema → Set
  matches sent expected = sent ≡ expected

  preserves : ∀ {s t} → matches s t → shape s ≡ shape t
  preserves = cong shape

  rejects : ∀ {s t} → shape s ≡ literal → shape t ≡ wrapped → ¬ matches s t
  rejects l r eq = apart (trans (sym l) (trans (preserves eq) r))
    where
    apart : ¬ (literal ≡ wrapped)
    apart ()

Pair : Set → Set
Pair A = A × (A → A)

registered : ∀ {A} → A → Pair A
registered x = x , (λ y → y)

observe : ∀ {A} → Spelling → Pair A → A
observe literal b = proj₂ b (proj₁ b)
observe wrapped b = proj₁ b

unchanged : ∀ {A} s (x : A) → observe s (registered x) ≡ x
unchanged literal x = refl
unchanged wrapped x = refl

-- The equality used for checked output values is a parameter. It need
-- not be literal equality. In particular this result does not presume
-- that stock conversion executes an opaque Unit eliminator.
module Output {A : Set} (_∼_ : A → A → Set) where
  accepts : Spelling → Pair A → A → Set
  accepts s b mark = observe s b ∼ mark

  branches-agree : ∀ (x : A) f →
    (observe literal (x , f) ∼ observe wrapped (x , f)) → f x ∼ x
  branches-agree x f h = h

  fixed-point : ∀ (x : A) f →
    f x ∼ x → (observe literal (x , f) ∼ observe wrapped (x , f))
  fixed-point x f h = h

  necessary : ∀ s x mark → accepts s (registered x) mark → x ∼ mark
  necessary literal x mark h = h
  necessary wrapped x mark h = h

  sufficient : ∀ s x mark → x ∼ mark → accepts s (registered x) mark
  sufficient literal x mark h = h
  sufficient wrapped x mark h = h

-- All three registered clients, over an arbitrary type. For Pi the
-- application argument itself is chosen from the last slot. For the
-- plain Sigma the registered second component is a variable. For the
-- mixed Sigma we also allow the wrapped control.
module Clients (A : Set) where
  data Kind : Set where
    function product mixed : Kind

  Payload : Kind → Set
  Payload function = A → A
  Payload product = A × A
  Payload mixed = Pair A

  value : ∀ k → A → Payload k
  value function x = λ y → y
  value product x = x , x
  value mixed x = registered x

  continue : ∀ k → Spelling → Payload k → A → A
  continue function s f last = f last
  continue product s b last = proj₁ b
  continue mixed s b last = observe s b

  original : ∀ k s x → continue k s (value k x) x ≡ x
  original function s x = refl
  original product s x = refl
  original mixed s x = unchanged s x

  transport : ∀ k s x (P : A → Set) → P (continue k s (value k x) x) → P x
  transport k s x P = subst P (original k s x)

  reread : ∀ x y → continue function literal (value function x) y ≡ y
  reread x y = refl

  retained : ∀ x y → continue product literal (value product x) y ≡ x
  retained x y = refl

  applied : ∀ s x y → continue mixed s (value mixed x) y ≡ x
  applied s x y = unchanged s x

-- Specialize to homogeneous Unit terms. "Checks" now means membership
-- in the constructor-beta congruence of OpenNormalization. It is a
-- mathematical conversion test, not a completeness claim for a.check.
record Equation (n : Nat) : Set where
  constructor goal
  field left right : Term n
open Equation

Checks : ∀ {n} → Equation n → Set
Checks e = left e ≈ right e

move : ∀ {m n} → Sub m n → Equation m → Equation n
move σ (goal a b) = goal (sub σ a) (sub σ b)

reindex : ∀ {m n} (σ : Sub m n) {e} → Checks e → Checks (move σ e)
reindex σ {goal a b} h = along σ h

moves : ∀ {m n k} (σ : Sub m n) (τ : Sub n k) e →
        move τ (move σ e) ≡ move (compose σ τ) e
moves σ τ (goal x y) rewrite composes σ τ x | composes σ τ y = refl

mixed-goal : ∀ {n} → Spelling → Term n → Term n → Equation n
mixed-goal s x mark = goal (observe s (registered x)) mark

original : ∀ {n} s → Checks (mixed-goal {n} s z z)
original s = identical (unchanged s z)

-- Genuine reindexing carries both sides, including the marked point.
carried : ∀ {m n} (σ : Sub m n) s →
          move σ (mixed-goal s z z) ≡ mixed-goal s (image σ) (image σ)
carried σ literal = refl
carried σ wrapped = refl

repaired : ∀ {m n} (σ : Sub m n) s →
           Checks (mixed-goal s (image σ) (image σ))
repaired σ s = identical (unchanged s (image σ))

-- Reconstructing the comparison against the NEW last slot z changes
-- only the right-hand side. It succeeds exactly on pointed maps.
Preserves : ∀ {m n} → Sub m n → Set
Preserves σ = image σ ≈ z

last-slot : ∀ {m n} → Sub m n → Spelling → Equation n
last-slot σ s = mixed-goal s (image σ) z

requires : ∀ {m n} (σ : Sub m n) s → Checks (last-slot σ s) → Preserves σ
requires σ s = Output.necessary _≈_ s (image σ) z

suffices : ∀ {m n} (σ : Sub m n) s → Preserves σ → Checks (last-slot σ s)
suffices σ s = Output.sufficient _≈_ s (image σ) z

unit : ∀ {n} → Preserves (identity {n})
unit = same

composable : ∀ {m n k} (σ : Sub m n) (τ : Sub n k) →
             Preserves σ → Preserves τ → Preserves (compose σ τ)
composable σ τ h k = join (along τ h) k

-- A chosen mark need not be the variable z. A receiver may use any
-- mark convertible to its transported value. The criterion composes.
Points : ∀ {m n} → Sub m n → Term m → Term n → Set
Points σ x y = sub σ x ≈ y

points-compose : ∀ {m n k} (σ : Sub m n) (τ : Sub n k) x y w →
                 Points σ x y → Points τ y w → Points (compose σ τ) x w
points-compose σ τ x y w p q =
  join (identical (sym (composes σ τ x))) (join (along τ p) q)

-- What is used from authentication of a mixed output b as (x,id).
-- These pointwise facts are premises, not a replacement for checking
-- an instance, its expected schema, or the predicate transport.
record Auth {n} (x : Term n) (b : Pair (Term n)) : Set where
  field
    first-correct : proj₁ b ≈ x
    acts-as-id : ∀ t → proj₂ b t ≈ t
open Auth

canonical : ∀ {n} (x : Term n) → Auth x (registered x)
canonical x = record { first-correct = same ; acts-as-id = λ _ → same }

-- Recover the mark from the authenticated first projection. If that
-- component is already delivered, no additional field is needed.
from-first : ∀ {n} {x : Term n} {b} → Auth x b → ∀ s →
             Checks (goal (observe s b) (proj₁ b))
from-first h literal = acts-as-id h _
from-first h wrapped = same

correct : ∀ {n} {x : Term n} {b} → Auth x b → ∀ s → observe s b ≈ x
correct h s = join (from-first h s) (first-correct h)

mark-necessary : ∀ {m n} (σ : Sub m n) x y {b} → Auth (sub σ x) b → ∀ s →
                 Checks (goal (observe s b) y) → Points σ x y
mark-necessary σ x y h s ok = join (back (correct h s)) ok

mark-sufficient : ∀ {m n} (σ : Sub m n) x y {b} → Auth (sub σ x) b → ∀ s →
                  Points σ x y → Checks (goal (observe s b) y)
mark-sufficient σ x y h s point = join (correct h s) point

-- Both the mark and the observed value may be passed on. Recovering
-- the original first projection commutes with any later substitution
-- up to conversion, including when that substitution creates redexes.
again : ∀ {m n} (σ : Sub m n) {x b} → Auth x b → ∀ s →
        Checks (goal (sub σ (observe s b)) (sub σ x))
again σ h s = along σ (correct h s)

-- Controls. In Sub 0 0 the numeral counts selectors. The target still
-- has a neutral z. Replacing the source z by star leaves that slot fresh.
module Fresh where
  apart : ¬ (_≈_ {zero} star z)
  apart e with sound e
  ... | ()

  carried-ok : ∀ s → Checks (move close (mixed-goal s z z))
  carried-ok s = reindex close {mixed-goal s z z} (original s)

  fails : ∀ s → ¬ Checks (last-slot close s)
  fails s ok = apart (requires close s ok)

  -- Literal and wrapped spelling change the equation for this different
  -- base. The two registered identity branches cannot be separated so.
  constant : Pair (Term zero)
  constant = z , (λ _ → star)

  branch-change : ¬ (observe literal constant ≈ observe wrapped constant)
  branch-change = apart

  bypass : Checks (goal (observe wrapped constant) z)
  bypass = same

  applied-fails : ¬ Checks (goal (observe literal constant) z)
  applied-fails = apart

  -- A separate distinction: an exact raw comparison of terms is
  -- stricter than the constructor congruence in the Agda fragment.
  other : Sub zero zero
  other = images (R z star) (λ ())

  convertible : Preserves other
  convertible = beta z

  raw-different : ¬ (image other ≡ z)
  raw-different ()
