{-# OPTIONS --safe --without-K #-}

-- What if the receiver keeps the raw word as well as both readings?
-- An adaptive probe can read any entire four-letter block at unit cost.
-- Even with free preprocessing of length, multiplicities and the two
-- finished answers, exact extension needs every block on every input.
module Wall1.OrbitProbes where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.SelfContainmentGenerativity
  using (⊥; ¬_; _≤_; s≤s; ≤-trans; Fin; fzero; fsuc; fin-inj-le; trans; sym; cong)
open import Wall1.TwoPins using (flip)
open import Wall1.RetainFour using (Word; stop; prior; add)
open import Wall1.OrbitHistory using (xor)
open import Wall1.OrbitDebt using
  (frame; summarize; Summary; bits; sample; answer; append-g; summary-correct)
import Wall1.OrbitDebt as D
open import Wall1.OrbitRollback using (front; front-q; prepends; prepends-q)
open import Wall1.OrbitAudit using (audit; fixed; project)

private
  variable n m : Nat

Row : Nat → Set
Row n = Fin n → Bool

tail : Row (suc n) → Row n
tail xs i = xs (fsuc i)

parity : Row n → Bool
parity {zero}  xs = false
parity {suc n} xs = xor (xs fzero) (parity (tail xs))

odd : Nat → Bool
odd zero    = false
odd (suc n) = flip (odd n)

-- Both gqgg and ggqg contain three g's and one q. Each toggles
-- coordinate 1. Only the second toggles coordinate 2.
block : Bool → Word → Word
block false w = add (prior (add (add w)))
block true  w = add (add (prior (add w)))

pack : Row n → Word
pack {zero}  xs = stop
pack {suc n} xs = block (xs fzero) (pack (tail xs))

private
  step : Bool → Summary → Summary
  step false f = front (front-q (front (front f)))
  step true  f = front (front (front-q (front f)))

  prepend : ∀ b w → step b (summarize w) ≡ summarize (block b w)
  prepend false w =
    trans (cong (λ t → front (front-q (front t))) (prepends w))
    (trans (cong (λ t → front (front-q t)) (prepends (add w)))
    (trans (cong front (prepends-q (add (add w)))) (prepends (prior (add (add w))))))
  prepend true w =
    trans (cong (λ t → front (front (front-q t))) (prepends w))
    (trans (cong (λ t → front (front t)) (prepends-q (add w)))
    (trans (cong front (prepends (prior (add w)))) (prepends (add (prior (add w))))))

  update : ∀ a b c → step a (frame D.zero b c) ≡ frame D.zero (flip b) (xor a c)
  update false b c = refl
  update true  b c = refl

action : (xs : Row n) → summarize (pack xs) ≡ frame D.zero (odd n) (parity xs)
action {zero}  xs = refl
action {suc n} xs =
  trans (sym (prepend (xs fzero) (pack (tail xs))))
    (trans (cong (step (xs fzero)) (action (tail xs)))
           (update (xs fzero) (odd n) (parity (tail xs))))

-- The entire audit, hence all forward and inverse first-coordinate
-- tests, is determined by n before the first probe.
constant-audit : (xs : Row n) → audit (pack xs) ≡ fixed (odd n)
constant-audit xs = cong project (action xs)

packet = sample (bits false false false)

target : Row n → Bool
target xs = answer packet (append-g (pack xs))

reveals : (xs : Row n) → target xs ≡ parity xs
reveals {n} xs =
  trans (sym (summary-correct (pack xs) (add stop) packet))
    (trans (cong (λ t → D.respond t (add stop) packet) (action xs))
           (reads (odd n) (parity xs)))
  where
  reads : ∀ b c → D.respond (frame D.zero b c) (add stop) packet ≡ c
  reads b false = refl
  reads b true  = refl

-- A decision tree may depend arbitrarily on n. Addresses need not be
-- in order, and both addresses and stopping can depend on replies.
data Tree (n : Nat) : Set where
  done : Bool → Tree n
  ask  : Fin n → (Bool → Tree n) → Tree n

run : Tree n → Row n → Bool
run (done b) xs = b
run (ask j k) xs = run (k (xs j)) xs

cost : Tree n → Row n → Nat
cost (done b) xs = zero
cost (ask j k) xs = suc (cost (k (xs j)) xs)

address : (t : Tree n) (xs : Row n) → Fin (cost t xs) → Fin n
address (ask j k) xs fzero = j
address (ask j k) xs (fsuc h) = address (k (xs j)) xs h

private
  change : Fin n → Row n → Row n
  change fzero xs fzero = flip (xs fzero)
  change fzero xs (fsuc j) = xs (fsuc j)
  change (fsuc i) xs fzero = xs fzero
  change (fsuc i) xs (fsuc j) = change i (tail xs) j

  toggles : (i : Fin n) (xs : Row n) → parity (change i xs) ≡ flip (parity xs)
  toggles fzero xs = left (xs fzero) (parity (tail xs))
    where
    left : ∀ b c → xor (flip b) c ≡ flip (xor b c)
    left false c = refl
    left true false = refl
    left true true = refl
  toggles (fsuc i) xs = trans (cong (xor (xs fzero)) (toggles i (tail xs))) (right (xs fzero) _)
    where
    right : ∀ b c → xor b (flip c) ≡ flip (xor b c)
    right false c = refl
    right true c = refl

  data Either (P Q : Set) : Set where
    same : P → Either P Q
    other : Q → Either P Q

  inspect : (i j : Fin n) (xs : Row n) → Either (j ≡ i) (change i xs j ≡ xs j)
  inspect fzero fzero xs = same refl
  inspect fzero (fsuc _) xs = other refl
  inspect (fsuc _) fzero xs = other refl
  inspect (fsuc i) (fsuc j) xs with inspect i j (tail xs)
  ... | same e = same (cong fsuc e)
  ... | other e = other e

  -- Locate an actual probe in the unmodified run by following its
  -- answers until the two runs must diverge.
  hit : (t : Tree n) (xs : Row n) (i : Fin n) →
        ¬ (run t (change i xs) ≡ run t xs) →
        Σ (Fin (cost t xs)) (λ j → address t xs j ≡ i)
  hit (done b) xs i ne = abort (ne refl)
    where
    abort : {A : Set} → ⊥ → A
    abort ()
  hit (ask j k) xs i ne with inspect i j xs
  ... | same e = fzero , e
  ... | other e with hit (k (xs j)) xs i
         (λ eq → ne (trans (cong (λ b → run (k b) (change i xs)) e) eq))
  ...   | p , at = fsuc p , at

  distinct : ∀ b → ¬ (flip b ≡ b)
  distinct false ()
  distinct true ()

Exact : Tree n → Set
Exact t = ∀ xs → run t xs ≡ target xs

module Necessary {n : Nat} (t : Tree n) (ok : Exact t) (xs : Row n) where
  private
    right-answer : ∀ ys → run t ys ≡ parity ys
    right-answer ys = trans (ok ys) (reveals ys)

    sensitive : ∀ i → ¬ (run t (change i xs) ≡ run t xs)
    sensitive i eq = distinct (parity xs)
      (trans (sym (toggles i xs))
             (trans (sym (right-answer (change i xs))) (trans eq (right-answer xs))))

  visited : (i : Fin n) → Σ (Fin (cost t xs)) (λ j → address t xs j ≡ i)
  visited i = hit t xs i (sensitive i)

  lower : n ≤ cost t xs
  lower = fin-inj-le (λ i → fst (visited i))
           (λ {i} {j} e → trans (sym (snd (visited i)))
              (trans (cong (address t xs) e) (snd (visited j))))

-- Tightness and the uniform consequence for families of decoders.
private
  scan : ∀ m → (Fin m → Fin n) → (Bool → Bool) → Tree n
  scan zero f k = done (k false)
  scan (suc m) f k = ask (f fzero)
    (λ b → scan m (λ i → f (fsuc i)) (λ d → k (xor b d)))

  scan-ok : ∀ m (f : Fin m → Fin n) k xs →
            run (scan m f k) xs ≡ k (parity (λ i → xs (f i)))
  scan-ok zero f k xs = refl
  scan-ok (suc m) f k xs = scan-ok m (λ i → f (fsuc i)) (λ d → k (xor (xs (f fzero)) d)) xs

  steps : ∀ m (f : Fin m → Fin n) k xs → cost (scan m f k) xs ≡ m
  steps zero f k xs = refl
  steps (suc m) f k xs =
    cong suc (steps m (λ i → f (fsuc i)) (λ d → k (xor (xs (f fzero)) d)) xs)

  too-many : ∀ n → ¬ (suc n ≤ n)
  too-many zero ()
  too-many (suc n) (s≤s e) = too-many n e

reader : (n : Nat) → Tree n
reader n = scan n (λ x → x) (λ b → b)

sufficient : ∀ n → Exact (reader n)
sufficient n xs = trans (scan-ok n (λ x → x) (λ b → b) xs) (sym (reveals xs))

sharp : ∀ n xs → cost (reader n) xs ≡ n
sharp n xs = steps n (λ x → x) (λ b → b) xs

unbounded : ∀ k (t : (n : Nat) → Tree n) → (∀ n → Exact (t n)) →
            ¬ (∀ n xs → cost (t n) xs ≤ k)
unbounded k t ok bound = too-many k (≤-trans (Necessary.lower (t (suc k)) (ok _) zeros)
                                             (bound (suc k) zeros))
  where
  zeros : Row (suc k)
  zeros _ = false
