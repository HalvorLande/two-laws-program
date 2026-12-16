{-# OPTIONS --safe --without-K #-}

-- Selection may precede Unit elimination. Each stored field is only
-- a choice of one of two projections. The later fixed expression may
-- have a large table, and uses derived operations in its leaves.
module Wall1.BranchSelectors where

open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.SelfContainmentGenerativity using
  (Fin; fzero; fsuc; fin-inj-le; Injective; _≤_; s≤s; z≤n; _⊎_; inl; inr; cong; trans; sym)
open import LawV2.WeakeningMarginalProvenance using (fin-sum-from; fin-sum-to; fin-sum-to-from)
open import Wall1.BitRequests using (power)
open import Wall1.BranchPivot
open import Wall1.BranchWords hiding (left; right)
open import Wall1.BranchPlan using (module Menu)
open import Wall1.OpenNormalization
open import Wall1.ObservedProgram using (run; naturality)
open import Wall1.DirectedEvidence using (_↝_; cast; then-do; use; reindex; change)
import Wall1.OpenSection as O

private variable
  n k m : Nat

-- Enumerate the complete binary tree of depth k. A code decides which
-- child to visit at each successive field. All images are old projections.
select : (k : Nat) → Fin (power k) → Fin k → Body zero
select (suc k) d i with fin-sum-from {power k} {power k} d | i
... | inl a | fzero = first
... | inr a | fzero = second
... | inl a | fsuc j = select k a j
... | inr a | fsuc j = select k a j

old : (k : Nat) (d : Fin (power k)) (i : Fin k) →
      (select k d i ≡ first) ⊎ (select k d i ≡ second)
old (suc k) d i with fin-sum-from {power k} {power k} d | i
... | inl a | fzero = inl refl
... | inr a | fzero = inr refl
... | inl a | fsuc j = old k a j
... | inr a | fsuc j = old k a j

chosen : (k : Nat) → Fin (power k) → Sub k 0
chosen k d = images z (select k d)

-- Install k projection tests at the indicated names. The leaves are
-- bodies in the two formal arguments and the ambient variable.
weaken : Body 0 → Body n
weaken point = point
weaken first = first
weaken second = second
weaken neutral = neutral
weaken (rec a b) = rec (weaken a) (weaken b)

restore : (s : Sub n zero) → image s ≡ z → (b : Body 0) → replace s (weaken b) ≡ b
restore s p point = refl
restore s p first = refl
restore s p second = refl
restore s p neutral rewrite p = refl
restore s p (rec a b) rewrite restore s p a | restore s p b = refl

left right : {k : Nat} → Fin (power k) → Fin (power (suc k))
left {k} d = fin-sum-to {power k} {power k} (inl d)
right {k} d = fin-sum-to {power k} {power k} (inr d)

tree : (k : Nat) → (Fin k → Fin n) → (Fin (power k) → Body 0) → Body n
tree zero f table = weaken (table fzero)
tree (suc k) f table = call (f fzero)
  (tree k (λ i → f (fsuc i)) (λ d → table (left {k} d)))
  (tree k (λ i → f (fsuc i)) (λ d → table (right {k} d)))

lookup : (k : Nat) (f : Fin k → Fin n) (table : Fin (power k) → Body 0)
         (s : Sub n zero) → image s ≡ z → (d : Fin (power k)) →
         (∀ i → body s (f i) ≡ select k d i) →
         replace s (tree k f table) ≡ table d
lookup zero f table s p fzero h = restore s p (table fzero)
lookup (suc k) f table s p d h with fin-sum-from {power k} {power k} d
                                     | fin-sum-to-from {power k} {power k} d
... | inl a | e rewrite h fzero =
  trans (lookup k (λ i → f (fsuc i)) (λ j → table (left {k} j))
             s p a (λ i → h (fsuc i))) (cong table e)
... | inr a | e rewrite h fzero =
  trans (lookup k (λ i → f (fsuc i)) (λ j → table (right {k} j))
             s p a (λ i → h (fsuc i))) (cong table e)

-- Reindexing preserves the number of calls on the evidence chain.
-- Extra calls *inside* a scrutinee or motive are not counted here.
private
  cat : {a b c : Term n} (h : a ↝ b) (g : b ↝ c) →
    slots (then-do h g) ≡ slots g + slots h
  cat h g = lengths (calls g) (calls h)

  alter : {a b x y : Term n} (i : a ≡ x) (j : b ≡ y) (h : a ↝ b) →
    slots (change i j h) ≡ slots h
  alter refl refl h = refl

price-map : {a b : Term n} (s : Sub n k) (h : a ↝ b) →
  slots (reindex s h) ≡ slots h
price-map s (cast p) = refl
price-map s (use A t) = alter (sym (applied s A star star)) (sym (applied s A t star))
                              (use (replace s A) (sub s t))
price-map s (then-do h g)
  rewrite cat (reindex s h) (reindex s g) | price-map s g | price-map s h = sym (cat h g)

-- Any finite table of moves on auxiliary symbols can now be compiled.
-- All rows use the very same fresh variable. Vary only the k projections.
module Table (k : Nat) {n : Nat} (h : O.Open n) (row : Fin (power k) → Sub n zero)
             (keep : ∀ i → image (row i) ≡ z) where
  s : Sub n k
  s = images z (λ j → tree k (λ i → i) (λ d → body (row d) j))

  program : O.Open k
  program = reindex s h

  price : slots program ≡ slots h
  price = price-map s h

  same-image : ∀ d (t : Term n) → sub (compose s (chosen k d)) t ≡ sub (row d) t
  same-image d star = refl
  same-image d z = sym (keep d)
  same-image d (R a b) rewrite same-image d a | same-image d b = refl
  same-image d (ask j a b)
    rewrite lookup k (λ i → i) (λ i → body (row i) j) (chosen k d) refl d (λ _ → refl)
          | same-image d a | same-image d b = refl

  equal : ∀ d → answer program (chosen k d) ≡ answer h (row d)
  equal d = trans (naturality (chosen k d) program star)
    (trans (cong (sub (chosen k d)) (naturality s h star))
      (trans (composes s (chosen k d) (run h star))
        (trans (same-image d (run h star)) (sym (naturality (row d) h star)))))

send : m ≤ n → Fin m → Fin n
send (s≤s p) fzero = fzero
send (s≤s p) (fsuc i) = fsuc (send p i)

receive : m ≤ n → Fin m → Fin n → Fin m
receive z≤n () j
receive (s≤s p) a fzero = fzero
receive (s≤s z≤n) a (fsuc _) = fzero
receive (s≤s (s≤s p)) a (fsuc i) = fsuc (receive (s≤s p) fzero i)

round : (p : m ≤ n) (a i : Fin m) → receive p a (send p i) ≡ i
round (s≤s p) a fzero = refl
round (s≤s (s≤s p)) a (fsuc i) = cong fsuc (round (s≤s p) fzero i)

-- Two independent minima. Any layout can use a minimal number of
-- binary choices. The choices are made once, shared by all slots.
module Binary (w : Fin (suc m) → Word) (k : Nat) where
  module M = Menu (Fin _) w

  record Service : Set where
    field
      program : O.Open k
      early-code : Fin (suc m) → Fin (power k)
      delivers : ∀ i → answer program (chosen k (early-code i)) ≈ write (w i)

  direct : Service → M.Realization
  direct h = record
    { arity = k ; program = program ; input = λ i → chosen k (early-code i)
    ; fresh = λ _ → same ; exact-at = delivers }
    where open Service h

  minimum : Injective w → Service → suc m ≤ power k
  minimum distinct h = fin-inj-le early-code inject
    where
    open Service h
    inject : Injective early-code
    inject {x} {y} e = distinct (faithful
      (join (back (delivers x)) (join
        (identical (cong (λ d → answer program (chosen k d)) e)) (delivers y))))

  module Encode (capacity : suc m ≤ power k) (layout : M.Layout) where
    module Initial = M.Realization (M.compile layout)
    decode : Fin (power k) → Fin (suc m)
    decode = receive capacity fzero

    keeps : ∀ d → image (Initial.input (decode d)) ≡ z
    keeps d = refl

    module T = Table k Initial.program (λ d → Initial.input (decode d)) keeps

    selected : ∀ i → answer T.program (chosen k (send capacity i)) ≈ write (w i)
    selected i = join (identical (T.equal (send capacity i)))
      (join (Initial.exact-at (decode (send capacity i)))
            (identical (cong (λ j → write (w j)) (round capacity fzero i))))

    service : Service
    service = record { program = T.program ; early-code = send capacity ; delivers = selected }

    optimal-at : slots (Service.program service) ≡ M.price layout
    optimal-at = trans T.price (M.upper layout)
