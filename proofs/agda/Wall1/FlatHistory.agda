{-# OPTIONS --safe --without-K #-}

module Wall1.FlatHistory where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.SelfContainmentGenerativity
  using (⊥; ⊥-elim; ¬_; ⊤; tt; _×_; _,_; _⊎_; inl; inr; cong; sym; trans; subst
        ; _≤_; z≤n; s≤s; ≤-refl; ≤-trans; _<_; Fin; fzero; fsuc; fin-inj-le)

-- Canonical states are unlabelled paths, newest first. The two cursors
-- are references to a tip and a suffix, not copies of the record.
Word = List Bool

size : {A : Set} → List A → Nat
size [] = 0
size (_ ∷ xs) = suc (size xs)

head : Word → Bool
head [] = false
head (b ∷ _) = b

record State : Set where
  constructor state
  field
    log cursor : Word
open State public

root : State
root = state [] []

data Move : Set where
  reset advance : Move

mode : Word → Move
mode [] = reset
mode (_ ∷ _) = advance

-- An oriented seal is a single public edge. The first two
-- directions must agree with the two currently exposed slots.
record Seal : Set where
  constructor seal
  field
    tip audit fresh : Bool
open Seal public

issue : State → Bool → Seal
issue (state h c) x = seal (head h) (head c) x

Allowed : State → Seal → Set
Allowed s a = a ≡ issue s (fresh a)

-- Operational cost counts a test of two heads, one cons,
-- and either a predecessor move or a reset to the new tip.
push : State → Bool → State
push (state h []) x = state (x ∷ h) (x ∷ h)
push (state h (_ ∷ c)) x = state (x ∷ h) c

load : Word → State
load [] = root
load (x ∷ h) = push (load h) x

private variable
  h k c d : Word
  s t : State
  x y : Bool
  a : Seal

written : (s : State) (x : Bool) → log (push s x) ≡ x ∷ log s
written (state _ []) x = refl
written (state _ (_ ∷ _)) x = refl

retained : (h : Word) → log (load h) ≡ h
retained [] = refl
retained (x ∷ h) = trans (written (load h) x) (cong (x ∷_) (retained h))

height : State → Nat
height s = size (log s)

strict : ∀ (s : State) x → height (push s x) ≡ suc (height s)
strict s x = cong size (written s x)

data Suffix : Word → Word → Set where
  same : Suffix h h
  older : Suffix c h → Suffix c (x ∷ h)

tail-ok : Suffix (x ∷ c) h → Suffix c h
tail-ok same = older same
tail-ok (older p) = older (tail-ok p)

backed : (h : Word) → Suffix (cursor (load h)) (log (load h))
backed [] = same
backed (x ∷ h) with load h | backed h
... | state k [] | p = same
... | state k (_ ∷ c) | p = older (tail-ok p)

-- All raw finite bundles compete, including malformed ones.
Legal : State → List Seal → Set
Legal s [] = ⊤
Legal s (a ∷ as) = Allowed s a × Legal (push s (fresh a)) as

integrate : State → List Seal → State
integrate s [] = s
integrate s (a ∷ as) = integrate (push s (fresh a)) as

extends : (s : State) (as : List Seal) → Suffix (log s) (log (integrate s as))
extends _ [] = same
extends s (a ∷ as) = chain one (extends (push s (fresh a)) as)
  where
  chain : ∀ {i j k} → Suffix i j → Suffix j k → Suffix i k
  chain p same = p
  chain p (older q) = older (chain p q)
  one : Suffix (log s) (log (push s (fresh a)))
  one rewrite written s (fresh a) = older same

new-choice : ∀ s → ¬ (issue s false ≡ issue s true)
new-choice s ()

touches-next : ∀ s b → ¬ Allowed (push s false) (issue (push s true) b)
touches-next (state h []) _ ()
touches-next (state h (_ ∷ c)) _ ()

-- Every bit stream gives one actual marked history. No limit
-- ordinal operation, global stream inspection or choice axiom.
path : (Nat → Bool) → Nat → State
path f zero = root
path f (suc n) = push (path f n) (f n)

depth : ∀ f n → height (path f n) ≡ n
depth f zero = refl
depth f (suc n) = trans (strict (path f n) (f n)) (cong suc (depth f n))

pop : Word → Word
pop [] = []
pop (_ ∷ h) = h

truncation : ∀ f n → pop (log (path f (suc n))) ≡ log (path f n)
truncation f n = cong pop (written (path f n) (f n))

reachable : ∀ f n → load (log (path f n)) ≡ path f n
reachable f zero = refl
reachable f (suc n) rewrite written (path f n) (f n) | reachable f n = refl
