{-# OPTIONS --safe --without-K #-}

-- A single separating experiment in the constant-Unit fragment.
-- Homogeneous raw terms, open z, and ONLY the constructor beta rule
-- with congruence. This is not a normalization theorem for the kernel.
module Wall1.NeutralReplay where

import Agda.Primitive
open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
open import LawV2.SelfContainmentGenerativity
  using (Fin; fzero; fsuc; sym; trans; cong; ¬_; Injective; ⊥; fin-inj-le; _≤_; s≤s)
open import Wall1.ContextualSeeds using (Seed; end; ask; Algebra; module Generic)

data Term : Set where
  star z : Term
  R : Term → Term → Term

infix 4 _≈_
data _≈_ : Term → Term → Set where
  beta : ∀ a → R a star ≈ a
  same : ∀ {t} → t ≈ t
  back : ∀ {a b} → a ≈ b → b ≈ a
  join : ∀ {a b c} → a ≈ b → b ≈ c → a ≈ c
  under : ∀ {a b x y} → a ≈ b → x ≈ y → R a x ≈ R b y

contract : Term → Term → Term
contract a star = a
contract a z = R a z
contract a (R b x) = R a (R b x)

nf : Term → Term
nf star = star
nf z = z
nf (R a x) = contract (nf a) (nf x)

sound : ∀ {x y} → x ≈ y → nf x ≡ nf y
sound (beta a) = refl
sound same = refl
sound (back p) = sym (sound p)
sound (join p q) = trans (sound p) (sound q)
sound (under p q) rewrite sound p | sound q = refl

reduces : ∀ x → x ≈ nf x
reduces star = same
reduces z = same
reduces (R a x) = join (under (reduces a) (reduces x)) (step (nf a) (nf x))
  where
  step : ∀ a x → R a x ≈ contract a x
  step a star = beta a
  step a z = same
  step a (R b t) = same

complete : ∀ x y → nf x ≡ nf y → x ≈ y
complete x y eq = join (reduces x) (join (identical eq) (back (reduces y)))
  where
  identical : ∀ {a b} → a ≡ b → a ≈ b
  identical refl = same

-- Neither scrutinee is the constructor. Reduction preserves both fields.
pair : Term → Term → Term
pair a b = R a (R b z)

tag : ∀ {n} → Fin n → Term
tag fzero = star
tag (fsuc i) = pair star (tag i)

body : ∀ {n} → Fin n → Term → Term → Term
body i a b = pair (tag i) (pair a b)

mark : Bool → Term
mark false = star
mark true = z

target : ∀ n → Algebra n Agda.Primitive.lzero
target n = record { A = Term ; mark = mark ; op = body }

probe : ∀ {n} → Seed n → Term
probe {n} = Algebra.fold (target n)

private
  tag-normal : ∀ {n} (i : Fin n) → nf (tag i) ≡ tag i
  tag-normal fzero = refl
  tag-normal (fsuc i) rewrite tag-normal i = refl

normal : ∀ {n} (p : Seed n) → nf (probe p) ≡ probe p
normal (end false) = refl
normal (end true) = refl
normal (ask i l r) rewrite tag-normal i | normal l | normal r = refl

-- The decoder has defaults on malformed data. On a genuine response
-- the distinct selector labels and both children are read literally.
private
  index : ∀ n → Term → Fin (suc n)
  index _ star = fzero
  index (suc n) (R star (R t z)) = fsuc (index n t)
  index _ _ = fzero

  indexed : ∀ n (i : Fin (suc n)) → index n (tag i) ≡ i
  indexed n fzero = refl
  indexed (suc n) (fsuc i) rewrite indexed n i = refl

decode : ∀ n → Term → Seed n
decode n star = end false
decode n z = end true
decode (suc n) (R t (R (R l (R r z)) z)) =
  ask (index n t) (decode (suc n) l) (decode (suc n) r)
decode _ _ = end false

round : ∀ {n} (p : Seed n) → decode n (probe p) ≡ p
round (end false) = refl
round (end true) = refl
round {suc n} (ask i l r) rewrite indexed n i | round l | round r = refl

module Cut {n} {C : Set} (save : Seed n → C) where
  -- Only this one specialized constructor equation must be returned.
  -- Either representative of its open conversion class suffices.
  module Exact (reply : C → Term)
               (law : ∀ p → reply (save p) ≈ R (probe p) star) where
    recover : C → Seed n
    recover c = decode n (nf (reply c))

    retract : ∀ p → recover (save p) ≡ p
    retract p = trans (cong (decode n) (trans (sound (law p)) (normal p))) (round p)

    injective : Injective save
    injective = Generic.separates save recover retract

    -- Every interpretation, at any target level, follows externally.
    all : ∀ {ℓ} (B : Algebra n ℓ) p →
          Algebra.fold B (recover (save p)) ≡ Algebra.fold B p
    all = Generic.replay save recover retract

  sufficient : (read : C → Seed n) → (∀ p → read (save p) ≡ p) →
               ∀ p → probe (read (save p)) ≈ R (probe p) star
  sufficient read h p rewrite h p = back (beta (probe p))

-- One repeatedly used selector suffices to defeat EVERY finite capacity.
private
  chain : Nat → Seed 1
  chain zero = end false
  chain (suc n) = ask fzero (chain n) (end true)

  length : Seed 1 → Nat
  length (end _) = zero
  length (ask _ p _) = suc (length p)

  measured : ∀ k → length (chain k) ≡ k
  measured zero = refl
  measured (suc k) rewrite measured k = refl

  number : ∀ {n} → Fin n → Nat
  number fzero = zero
  number (fsuc i) = suc (number i)

  mono : ∀ {n} → Injective (number {n})
  mono {x = fzero} {fzero} refl = refl
  mono {x = fsuc i} {fsuc j} e = cong fsuc (mono (pred e))
    where
    pred : ∀ {i j} → suc i ≡ suc j → i ≡ j
    pred refl = refl

  impossible : ∀ n → ¬ (suc n ≤ n)
  impossible zero ()
  impossible (suc n) (s≤s p) = impossible n p

unbounded : ∀ {C : Set} k (pack : C → Fin k) → Injective pack →
            (save : Seed 1 → C) → Injective save → ⊥
unbounded k pack inj save kept = impossible k
  (fin-inj-le (λ i → pack (save (chain (number i))))
    (λ {i} {j} e → mono (trans (sym (measured (number i)))
      (trans (cong length (kept (inj e))) (measured (number j))))))

-- If z is also closed, all terms in this fragment reduce to star.
close : Term → Term
close star = star
close z = star
close (R a x) = R (close a) (close x)

collapse : ∀ x → close x ≈ star
collapse star = same
collapse z = same
collapse (R a x) = join (under (collapse a) (collapse x)) (beta star)

-- Even if the client receives no representative, a later challenge
-- suffices. Require one positive witness per source and soundness for
-- every candidate. No decidability, negative evidence or extraction
-- from a proof of conversion is assumed.
module Challenge {n} {C : Set} (save : Seed n → C)
                 (accept : C → Term → Set)
                 (yes : ∀ p → accept (save p) (probe p))
                 (safe : ∀ p t → accept (save p) t → R (probe p) star ≈ t) where
  private
    shared : ∀ p q → save p ≡ save q → accept (save p) (probe q)
    shared p q e rewrite e = yes q

  separates : Injective save
  separates {p} {q} e = trans (sym (round p)) (trans (cong (decode n) equal) (round q))
    where
    equal : probe p ≡ probe q
    equal = trans (sym (normal p)) (trans (sound (safe p (probe q) (shared p q e))) (normal q))

-- Exact alternative on stored expressions, using only comparison of
-- normal forms. A public implementation would have to license this cut.
test : ∀ {n} → Seed n → Term → Set
test p t = probe p ≡ nf t

positive : ∀ {n} (p : Seed n) → test p (probe p)
positive p = sym (normal p)

honest : ∀ {n} (p : Seed n) t → test p t → R (probe p) star ≈ t
honest p t e = complete _ _ (trans (normal p) e)

module One {C : Set} (save : Seed 1 → C) (accept : C → Term → Set)
           (yes : ∀ p → accept (save p) (probe p))
           (safe : ∀ p t → accept (save p) t → R (probe p) star ≈ t) where
  too-small : ∀ k (pack : C → Fin k) → Injective pack → ⊥
  too-small k pack inj = unbounded k pack inj save (Challenge.separates save accept yes safe)
