{-# OPTIONS --safe --without-K #-}

module Wall1.FlatMachine where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.SelfContainmentGenerativity
  using (⊥; ⊥-elim; ¬_; ⊤; tt; _×_; _,_; _⊎_; inl; inr; cong; sym; trans; subst
        ; _≤_; z≤n; s≤s; ≤-refl; ≤-trans; _<_; Fin; fzero; fsuc; fin-inj-le)

open import Wall1.FlatHistory
import Wall1.FlatPorts as P
import Wall1.DiscreteGrowth as D

private variable
  n : Nat
  h c : Word
  x : Bool
  s : State

-- A mathematical position is used for the refinement proof only.
-- The device has three heads. It never computes a numerical address.
stored : Word → P.Tape
stored [] _ = false
stored (b ∷ h) i with D.compare (size h) i
... | inl _ = b
... | inr _ = stored h i

cell : Word → Nat → Bool
cell _ zero = false
cell h (suc i) = stored h i

at-tip : (h : Word) → cell h (size h) ≡ head h
at-tip [] = refl
at-tip (x ∷ h) with D.compare (size h) (size h)
... | inl _ = refl
... | inr bad = ⊥-elim (bad ≤-refl)

kept : ∀ h x → P.Same (size h) (stored (x ∷ h)) (stored h)
kept h x i p with D.compare (size h) i
... | inl q = ⊥-elim (D.larger (≤-trans p q))
... | inr _ = refl

private
  up : n ≤ suc n
  up {zero} = z≤n
  up {suc n} = s≤s up

shorter : Suffix c h → size c ≤ size h
shorter same = ≤-refl
shorter (older p) = ≤-trans (shorter p) up

address : Suffix c h → cell h (size c) ≡ head c
address {c} same = at-tip c
address {[]} (older p) = refl
address {b ∷ c} (older {h = h} {x = x} p) =
  trans (kept h x (size c) (shorter p)) (address p)

-- Invariant n = a + j. The audit head is at a and the standby
-- head at j. If a=0 then j=n already. The role swap is a finite
-- control change and neither physical head jumps.
data Order : Set where
  rotate move : Order

order : Nat → Order
order zero = rotate
order (suc _) = move

next-a next-j : Nat → Nat → Nat
next-a zero j = suc j
next-a (suc a) j = a
next-j zero j = zero
next-j (suc a) j = suc (suc j)

record Heads (s : State) : Set where
  constructor heads
  field
    a j : Nat
    tracks : a ≡ size (cursor s)
    balance : a + j ≡ height s
open Heads public

start : Heads root
start = heads 0 0 refl refl

private
  plus0 : ∀ a → a + 0 ≡ a
  plus0 zero = refl
  plus0 (suc a) = cong suc (plus0 a)

  plus1 : ∀ a j → a + suc j ≡ suc (a + j)
  plus1 zero j = refl
  plus1 (suc a) j = cong suc (plus1 a j)

go : ∀ {s} (v : Heads s) x →
     Σ (Heads (push s x)) λ w →
       (a w ≡ next-a (a v) (j v)) × (j w ≡ next-j (a v) (j v))
go {state h []} (heads .0 j refl eq) x =
  heads (suc j) 0 (cong suc eq) (trans (plus0 (suc j)) (cong suc eq)) , refl , refl
go {state h (b ∷ c)} (heads .(suc _) j refl eq) x =
  heads (size c) (suc (suc j)) refl
    (trans (plus1 (size c) (suc j)) (cong suc (trans (plus1 (size c) j) eq))) ,
  refl , refl

placement : (h : Word) → Heads (load h)
placement [] = start
placement (x ∷ h) = fst (go (placement h) x)

-- A cell under each head suffices for the whole current decision.
emit : (s : State) → Heads s → Bool → Seal
emit s v = seal (cell (log s) (height s)) (cell (log s) (a v))

implements : (h : Word) (v : Heads (load h)) (x : Bool) →
             emit (load h) v x ≡ issue (load h) x
implements h v x rewrite tracks v | at-tip (log (load h)) | address (backed h) = refl

-- At n+1 the new slot has exactly the new outcome; old
-- observations and every comparison on them persist.
puts : (s : State) (x : Bool) → stored (log (push s x)) (height s) ≡ x
puts s x rewrite written s x = at-tip (x ∷ log s)

retains : (s : State) (x : Bool) →
          P.Same (height s) (stored (log (push s x))) (stored (log s))
retains s x rewrite written s x = kept (log s) x

match-kept : (s : State) (x : Bool) (q : P.Tape) →
             P.Same (height s) (P.compare-at (stored (log (push s x))) q)
                               (P.compare-at (stored (log s)) q)
match-kept s x q i p = cong (λ b → P.match b (q i)) (retains s x i p)

-- No fixed name for the newest position is needed in the controller.
-- The proof here identifies its semantic chronological address.
different : (s : State) → ¬ (stored (log (push s false)) (height s)
                           ≡ stored (log (push s true)) (height s))
different s p with trans (sym (puts s false)) (trans p (puts s true))
... | ()
