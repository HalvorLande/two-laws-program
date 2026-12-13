{-# OPTIONS --safe --without-K #-}

module Wall1.SuffixCriterion where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Unit using (⊤; tt)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Wall1.PointModel hiding (point)
open import Wall1.PointIso using (Upper; first-color; second-color; ceiling; upper; antisym)
open import Wall1.PointTests using (Legal; module Return; palette-ok)
open import Wall1.SuffixDisplay using (over; insert; Earlier; pair-eq)
open Frame
open Map
open Term
open Family
open Code
open Ext
open Ordered
open Standard
open _⊆_
open Earlier

private
  fixed : ∀ {x} → Upper x → raise x ≡ x
  fixed first-color = refl
  fixed second-color = refl
  fixed ceiling = refl

  unique : ∀ {x y} → Upper x → (p q : x ≤ y) → p ≡ q
  unique first-color same same = refl
  unique first-color ltop ltop = refl
  unique second-color same same = refl
  unique second-color rtop rtop = refl
  unique ceiling same same = refl

  sym : ∀ {X : Set} {a b : X} → a ≡ b → b ≡ a
  sym refl = refl

-- Any family on the six-stage line whose initial fiber is supported
-- in the upper three values. The output challenge remains in the same
-- small menu. Later fibers need not be constant or have a top.
module Test (D : Family Line) (colors : ∀ {a} → has (fiber D (test o)) a → Upper a) where
  open Return D hiding (extract; End)
  old-code = F o
  Old = context (pull D (insert single))
  i : Map Old Data
  i = over (insert single) D

  -- A section for every dependent point program with point computation.
  Extends : (C : Family Data) → Term Old (pull C i) → Set
  Extends C c = Σ (Term Data C) (λ f → ∀ a → value f (act i a) ≡ value c a)

  All : Set₁
  All = (C : Family Data) → Legal C → (c : Term Old (pull C i)) → Extends C c

  -- A single admissible challenge with an old identity client.
  slice : V → Code
  has (slice d) a = Σ (has old-code a) (λ _ → a ≤ d)
  closed (slice d) {v} (p , q) = change (has (slice d)) (sym (fixed (colors p))) (p , q)
  standard (slice d) = standard old-code
  thin (slice d) (p , u) (q , v) rewrite thin old-code p q | unique (colors q) u v = refl

  challenge : Family Data
  fiber challenge x = slice (new x)
  up (along challenge h) (p , q) = p , chain q (entry h)

  allowed : Legal challenge
  allowed x = upper (λ p → colors (fst p))

  read-old : Term Old (pull challenge i)
  value read-old = new
  member read-old a = valid a , same
  increasing read-old h = entry h
  canonical read-old h = last h

  -- A return that never exceeds the independent input makes i a
  -- left adjoint *between orders of environments*. This is not a
  -- code-level adjoint to reindexing of families.
  record Lower : Set where
    field
      B : Back
      computes : Law B
      smaller : ∀ x → value B x ≤ new x

    pick : Env Data → Env Old
    pick x = extend tt (value B x) (member B x)

    point : ∀ x → new (old x) ≡ o → value B x ≡ new x
    point (extend (extend tt .o tt) d p) refl = computes p

    adjoint : Earlier i
    act (back adjoint) = pick
    mono (back adjoint) p = both tt (increasing B p)
    ground (back adjoint) p = ready tt (canonical B p)
    split adjoint (extend tt v p) = pair-eq _ _ refl (computes p)
    below adjoint x = both (both tt least) (smaller x)
    standard-at adjoint {x} p = pair-eq _ _
      (pair-eq _ _ refl (sym (last (previous p)))) (point x (last (previous p)))

  extract : Extends challenge read-old → Lower
  value (Lower.B (extract (f , eq))) = value f
  member (Lower.B (extract (f , eq))) x = fst (member f x)
  increasing (Lower.B (extract (f , eq))) = increasing f
  canonical (Lower.B (extract (f , eq))) = canonical f
  Lower.computes (extract (f , eq)) p = eq (extend tt _ p)
  Lower.smaller (extract (f , eq)) x = snd (member f x)

  necessary : All → Lower
  necessary e = extract (e challenge allowed read-old)

  sufficient : Lower → All
  sufficient L C _ c = Client.extend-all e C c , Client.beta e C c
    where e = Lower.adjoint L

  -- The last fiber alone decides all dependent extension requests.
  -- Every final d must have a greatest old member below it.
  record Endpoint : Set where
    field
      best : ∀ {d} → has (F high) d → V
      lands : ∀ {d} (p : has (F high) d) → has old-code (best p)
      le : ∀ {d} (p : has (F high) d) → best p ≤ d
      maximal : ∀ {a d} (p : has (F high) d) → has old-code a → a ≤ d → a ≤ best p

    to-lower : Lower
    value (Lower.B to-lower) x = best (include {new (old x)} (valid x))
    member (Lower.B to-lower) x = lands (include {new (old x)} (valid x))
    increasing (Lower.B to-lower) {x} {y} h = maximal (include {new (old y)} (valid y))
      (lands (include {new (old x)} (valid x))) (chain (le (include {new (old x)} (valid x))) (entry h))
    canonical (Lower.B to-lower) {extend (extend tt z tt) v p} s with last (previous s)
    ... | refl = change (standard old-code)
      (antisym (maximal (include {o} p) p same) (le (include {o} p))) (last s)
    Lower.computes to-lower p =
      antisym (le (include {o} p)) (maximal (include {o} p) p same)
    Lower.smaller to-lower x = le (include {new (old x)} (valid x))

  endpoint : Lower → Endpoint
  Endpoint.best (endpoint L) p = value (Lower.B L) (at {high} p)
  Endpoint.lands (endpoint L) p = member (Lower.B L) (at {high} p)
  Endpoint.le (endpoint L) p = Lower.smaller L (at {high} p)
  Endpoint.maximal (endpoint L) p q u = change (_≤ value (Lower.B L) (at {high} p))
    (Lower.computes L q)
    (increasing (Lower.B L) {at {o} q} {at {high} p} (both (both tt least) u))
