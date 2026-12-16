{-# OPTIONS --safe --without-K #-}

module Wall1.FlatStress where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.SelfContainmentGenerativity
  using (⊥; ⊥-elim; ¬_; ⊤; tt; _×_; _,_; _⊎_; inl; inr; cong; sym; trans; subst
        ; _≤_; z≤n; s≤s; ≤-refl; ≤-trans; _<_; Fin; fzero; fsuc; fin-inj-le)

import Wall1.FlatPorts as P
open import Wall1.FlatSelection
open import Wall1.Marginal using (Gain; Packing; Scaled; Dominates; _⊑_)
open import LawV2.ResponseCompleteness using (≤-add-mono)
import Wall1.DiscreteGrowth as D

-- Stress the model with exactly one paid service per independent
-- coordinate AND full revalidation of each intermediate record.
-- The obstruction below also covers unbounded batch proposals.
private variable
  k n i j d : Nat

private
  lift : ∀ {m} → m ≤ suc m
  lift {zero} = z≤n
  lift {suc _} = s≤s lift

  last : ∀ {n j} → j < suc n → ¬ (j < n) → j ≡ n
  last {zero} {suc _} (s≤s ()) _
  last {zero} {zero} p h = refl
  last {suc n} {zero} p h = ⊥-elim (h (s≤s z≤n))
  last {suc n} {suc j} (s≤s p) h = cong suc (last p (λ q → h (s≤s q)))

  slot : (k n j : Nat) → j < (k + n) → ¬ (j < n) → Fin k
  slot zero n j h p = ⊥-elim (p h)
  slot (suc k) n j h p with D.compare (suc j) (k + n)
  ... | inl q = fsuc (slot k n j q p)
  ... | inr _ = fzero

  read : (k n : Nat) → Fin k → Nat
  read (suc k) n fzero = k + n
  read (suc k) n (fsuc l) = read k n l

  restore : (k n j : Nat) (h : j < (k + n)) (p : ¬ (j < n)) →
            read k n (slot k n j h p) ≡ j
  restore zero n j h p = ⊥-elim (p h)
  restore (suc k) n j h p with D.compare (suc j) (k + n)
  ... | inl q = restore k n j q p
  ... | inr q = sym (last h q)

  Changes : Nat → Nat → P.Test → Set
  Changes k n = Gain (P.Ports n) (P.Ports (k + n))

  code : ∀ k n q → Changes k n q → Fin k
  code k n (i , .i) ((refl , h) , no) = slot k n i h (λ p → no (refl , p))

  diag : Nat → P.Test
  diag j = j , j

  exact : ∀ k n q (z : Changes k n q) → diag (read k n (code k n q z)) ≡ q
  exact k n (i , .i) ((refl , h) , no) =
    cong diag (restore k n i h (λ p → no (refl , p)))

at-most : ∀ k n → Packing P.Apart (Changes k n) i → i ≤ k
at-most k n (q , p , sep) = fin-inj-le (λ l → code k n (q l) (p l)) inject
  where
  inject : ∀ {l r} → code k n (q l) (p l) ≡ code k n (q r) (p r) → l ≡ r
  inject {l} {r} e with D.fin-eq l r
  ... | inl z = z
  ... | inr z with sep l r z
  ...   | v , bad = ⊥-elim (bad (cong (λ c → P.run c v)
    (trans (sym (exact k n (q l) (p l))) (trans (cong (λ a → diag (read k n a)) e)
                                                   (exact k n (q r) (p r))))))

private
  mono : ∀ d → i ≤ k → d * i ≤ d * k
  mono zero _ = z≤n
  mono (suc d) h = ≤-add-mono h (mono d h)

  plus : ∀ a b c → a + (b + c) ≡ b + (a + c)
  plus zero b c = refl
  plus (suc a) b c = trans (cong suc (plus a b c)) (sym (shift b (a + c)))
    where
    shift : ∀ m p → m + suc p ≡ suc (m + p)
    shift zero p = refl
    shift (suc m) p = cong suc (shift m p)

  times : ∀ d k → d * suc k ≡ d + d * k
  times zero k = refl
  times (suc d) k rewrite times d k = cong suc (plus k d (d * k))

  enough : ∀ d n k → d ≤ n → d * k ≤ bill replay n k
  enough zero n zero _ = z≤n
  enough (suc d) n zero (s≤s p) = enough d _ zero p
  enough d n (suc k) p rewrite times d k =
    ≤-add-mono (≤-trans p lift) (enough d (suc n) k (≤-trans p lift))

over : ∀ n d k → d ≤ n → (d * suc k) < bill replay n (suc k)
over n d k p rewrite times d k =
  ≤-add-mono (s≤s p) (enough d (suc n) k (≤-trans p lift))

no-batching : ∀ n d k → d ≤ n →
  ¬ (Scaled P.Apart d (Changes (suc k) n) (bill replay n (suc k)))
no-batching n d k p (m , le , pack) =
  D.larger (≤-trans (over n d k p) (≤-trans le (mono d (at-most (suc k) n pack))))
