{-# OPTIONS --safe --without-K #-}

module Wall1.UniformReceiver where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (_∷_)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import LawV2.SelfContainmentGenerativity using
  (⊤; tt; _×_; _,_; ¬_; fzero; cong; sym; trans; subst; _≤_; z≤n; s≤s; ≤-refl; ≤-trans)
open import Wall1.OpenNormalization using
  (Term; Sub; image; body; apply; sub; _≈_; join; identical; Chain; resume; nf; flatten)
open import Wall1.SelectorReceiver using
  (Template; point; mark; slot; elim; Steps; start; fire; Plan; plan; length; budget
  ; Op; eval; run; symbolic; terminal; Matches; generic; every; any-chain)
import Wall1.SelectorReceiver as R
import Wall1.SelectorCost as C
import Wall1.SelectorLimit as L
import Wall1.FixedNeutral as F

-- One fixed straight-line receiver at each k. Only the data in its
-- 2k argument templates and single output template vary with the payload.
-- Templates contain no operations on the opaque selector. Their sizes
-- are unrestricted and earlier slots may be read arbitrarily often.
Ports : Nat → Set
Ports zero = ⊤
Ports (suc k) = Ports k × Template × Template

Payload : Nat → Set
Payload k = Ports k × Template

wire : ∀ k → Ports k → Steps
wire zero _ = start
wire (suc k) (xs , a , b) = fire (wire k xs) a b

skeleton : ∀ k → Payload k → Plan
skeleton k (xs , u) = plan (wire k xs) u

private
  exact : ∀ k xs → length (wire k xs) ≡ k
  exact zero _ = refl
  exact (suc k) (xs , a , b) = cong suc (exact k xs)

  inputs : ∀ s → Ports (length s)
  inputs start = tt
  inputs (fire s a b) = inputs s , a , b

  restores : ∀ s → wire (length s) (inputs s) ≡ s
  restores start = refl
  restores (fire s a b) rewrite restores s = refl

fixed : ∀ k p → budget (skeleton k p) ≡ k
fixed k (xs , u) = exact k xs

pack : ∀ r → Payload (budget r)
pack (plan s u) = inputs s , u

round : ∀ r → skeleton (budget r) (pack r) ≡ r
round (plan s u) rewrite restores s = refl

-- Append one unused call. Its result is the new slot zero, so shift
-- every old result address in the final template, even out-of-range
-- ones. No earlier argument templates need to change.
shift : Template → Template
shift point = point
shift mark = mark
shift (slot i) = slot (suc i)
shift (elim a b) = elim (shift a) (shift b)

extra : ∀ {k} → Payload k → Payload (suc k)
extra (xs , u) = (xs , point , point) , shift u

private
  shifted : ∀ {n} (w : Term n) v vs t → eval w (v ∷ vs) (shift t) ≡ eval w vs t
  shifted w v vs point = refl
  shifted w v vs mark = refl
  shifted w v vs (slot i) = refl
  shifted w v vs (elim a b) rewrite shifted w v vs a | shifted w v vs b = refl

  unused : ∀ {n} (w : Term n) (op : Op n) k p →
           run w op (skeleton (suc k) (extra p)) ≡ run w op (skeleton k p)
  unused w op k (xs , u) = shifted w _ _ u

  -- The proof of the bound is used by the encoder only. Convert it
  -- into a list of extra positions to append at the end of the plan.
  data Extend (k : Nat) : Nat → Set where
    keep : Extend k k
    more : ∀ {j} → Extend k j → Extend k (suc j)

  step : ∀ {i j} → Extend i j → Extend (suc i) (suc j)
  step keep = keep
  step (more h) = more (step h)

  distance : ∀ {i j} → i ≤ j → Extend i j
  distance {j = zero} z≤n = keep
  distance {j = suc j} z≤n = more (distance {j = j} z≤n)
  distance (s≤s h) = step (distance h)

  append : ∀ {i j} → Extend i j → Payload i → Payload j
  append keep p = p
  append (more h) p = extra (append h p)

  preserves : ∀ {n i j} (w : Term n) (op : Op n) (h : Extend i j) p →
              run w op (skeleton j (append h p)) ≡ run w op (skeleton i p)
  preserves w op keep p = refl
  preserves w op (more {j} h) p =
    trans (unused w op j (append h p)) (preserves w op h p)

pad : ∀ k r → budget r ≤ k → Payload k
pad k r h = append (distance h) (pack r)

-- Literal agreement for any mark and total operation. The additional
-- live calls still count even though their outputs are never consulted.
padded : ∀ {n} (w : Term n) (op : Op n) k r h →
         run w op (skeleton k (pad k r h)) ≡ run w op r
padded w op k r h = trans (preserves w op (distance h) (pack r)) (cong (run w op) (round r))

-- The encoder sees only d. It has no access to either the live mark
-- or the operation. It returns data for the same k-call skeleton for
-- every member of the family. Only the two opaque probes are requested.
Uniform : ∀ {D : Set} → Nat → (D → Term 1) → Set
Uniform {D} k f = Σ (D → Payload k) (λ send →
                    ∀ d → Matches (f d) (skeleton k (send d)))

Bound : ∀ {D : Set} → Nat → (D → Term 1) → Set
Bound k f = ∀ d → C.cost (f d) ≤ k

lower : ∀ {D : Set} k (f : D → Term 1) → Uniform k f → Bound k f
lower k f (send , correct) d =
  R.lower k (f d) (skeleton k (send d) , fits , correct d)
  where
  fits : budget (skeleton k (send d)) ≤ k
  fits = subst (_≤ k) (sym (fixed k (send d))) ≤-refl

private
  prepare : ∀ {k t} → R.AtMost k t → Payload k
  prepare {k} (r , fits , _) = pad k r fits

  agrees : ∀ {k t} (h : R.AtMost k t) → Matches t (skeleton k (prepare {k} {t} h))
  agrees {k} (r , fits , p , q) =
    join (identical (same F.plain)) p , join (identical (same F.tagged)) q
    where
    same : ∀ (σ : Sub 1 zero) → terminal σ (skeleton k (pad k r fits)) ≡ terminal σ r
    same σ = padded (image σ) (apply (body σ fzero)) k r fits

upper : ∀ {D : Set} k (f : D → Term 1) → Bound k f → Uniform k f
upper k f h = (λ d → prepare {k} {f d} (R.upper k (f d) (h d))) ,
              (λ d → agrees {k} {f d} (R.upper k (f d) (h d)))

-- This very encoder already covers every other terminal substitution
-- and, by external symbolic execution, permits all later open cuts.
module Consequences {D : Set} {k} (f : D → Term 1) (u : Uniform k f) where
  open import Agda.Builtin.Sigma using (fst; snd)

  receiver : D → Plan
  receiver d = skeleton k (fst u d)

  all-terminals : ∀ {m} d (σ : Sub 1 m) → terminal σ (receiver d) ≈ sub σ (f d)
  all-terminals d = every (f d) (receiver d) (generic (f d) (receiver d) (snd u d))

  all-cuts : ∀ {m} d (cs : Chain 1 m) →
             resume cs (nf (symbolic (receiver d))) ≡ nf (sub (flatten cs) (f d))
  all-cuts d = any-chain (f d) (receiver d) (snd u d)

-- Every next budget strictly enlarges the class, already at selector
-- depth at most one. At each k the constant family has cost k + 1.
raise : ∀ {D : Set} k (f : D → Term 1) → Uniform k f → Uniform (suc k) f
raise k f u = upper (suc k) f (λ d → ≤-trans (lower k f u d) (one-more k))
  where
  one-more : ∀ j → j ≤ suc j
  one-more zero = z≤n
  one-more (suc j) = s≤s (one-more j)

private
  impossible : ∀ k → ¬ (suc k ≤ k)
  impossible zero ()
  impossible (suc k) (s≤s h) = impossible k h

witness : Nat → ⊤ → Term 1
witness k _ = L.flat (suc k)

enough : ∀ k → Uniform (suc k) (witness k)
enough k = upper (suc k) (witness k) (λ _ →
  subst (_≤ suc k) (sym (L.flat-cost (suc k))) ≤-refl)

strict : ∀ k → ¬ Uniform k (witness k)
strict k u = impossible k (subst (_≤ k) (L.flat-cost (suc k)) (lower k (witness k) u tt))

no-fixed-k : ∀ k → ¬ Uniform k L.flat
no-fixed-k k u = impossible k (subst (_≤ k) (L.flat-cost (suc k)) (lower k L.flat u (suc k)))
