{-# OPTIONS --safe --without-K #-}

module Wall1.FlatRecurrence where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.SelfContainmentGenerativity
  using (⊥; ⊥-elim; ¬_; ⊤; tt; _×_; _,_; _⊎_; inl; inr; cong; sym; trans; subst
        ; _≤_; z≤n; s≤s; ≤-refl; ≤-trans; _<_; Fin; fzero; fsuc; fin-inj-le)

open import Wall1.FlatHistory
import Wall1.FlatMachine as M

-- Stronger than distinguishability by some hypothetical experiment:
-- on EVERY actual stream, every stored bit is consulted arbitrarily
-- late, even if nobody asks for an audit.
private
  up : ∀ {n} → n ≤ suc n
  up {zero} = z≤n
  up {suc _} = s≤s up

  below : ∀ {i n} → i ≤ suc n → (i ≡ suc n) ⊎ (i ≤ n)
  below {zero} p = inr z≤n
  below {suc i} {zero} (s≤s z≤n) = inl refl
  below {suc i} {suc n} (s≤s p) with below p
  ... | inl e = inl (cong suc e)
  ... | inr h = inr (s≤s h)

module Stream (f : Nat → Bool) where
  pos : Nat → Nat
  pos n = size (cursor (path f n))

  restart : ∀ n → pos n ≡ 0 → pos (suc n) ≡ suc n
  restart n p with path f n | depth f n
  ... | state h [] | e = cong suc e

  advance-one : ∀ n k → pos n ≡ suc k → pos (suc n) ≡ k
  advance-one n k p with path f n
  ... | state h (x ∷ c) = cancel p
    where
    cancel : ∀ {a b} → suc a ≡ suc b → a ≡ b
    cancel refl = refl

  sweep : ∀ k i n → pos n ≡ k → i ≤ k → Σ Nat λ m → (n ≤ m) × (pos m ≡ i)
  sweep zero zero n eq le = n , ≤-refl , eq
  sweep (suc k) i n eq le with below le
  ... | inl e = n , ≤-refl , trans eq (sym e)
  ... | inr l with sweep k i (suc n) (advance-one n k eq) l
  ...   | m , p , q = m , ≤-trans up p , q

  visits : ∀ n i → i < n → Σ Nat λ m → (n ≤ m) × (pos m ≡ suc i)
  visits n i p with sweep (pos n) 0 n refl z≤n
  ... | r , l , e with sweep (suc r) (suc i) (suc r) (restart r e)
                           (≤-trans p (≤-trans l up))
  ...   | m , g , h = m , ≤-trans l (≤-trans up g) , h

  record-at : ∀ n i → i < n → M.stored (log (path f n)) i ≡ f i
  record-at (suc n) i p with below p
  ... | inl e = now (cancel e)
    where
    cancel : ∀ {a b} → suc a ≡ suc b → a ≡ b
    cancel refl = refl
    now : i ≡ n → M.stored (log (path f (suc n))) i ≡ f i
    now refl = trans (cong (M.stored (log (path f (suc n)))) (sym (depth f n)))
                     (M.puts (path f n) (f n))
  ... | inr l = trans (M.retains (path f n) (f n) i
                         (subst (λ k → i < k) (sym (depth f n)) l)) (record-at n i l)

  private
    ok : ∀ m → Suffix (cursor (path f m)) (log (path f m))
    ok m = subst (λ s → Suffix (cursor s) (log s)) (reachable f m) (backed (log (path f m)))

  binding : ∀ n i → i < n → Σ Nat λ m →
    (n ≤ m) × (pos m ≡ suc i) ×
    (∀ a → Allowed (path f m) a → audit a ≡ f i)
  binding n i p with visits n i p
  ... | m , l , q = m , l , q , λ a e → trans (cong audit e)
    (trans (sym (M.address (ok m)))
      (trans (cong (M.cell (log (path f m))) q) (record-at m i (≤-trans p l))))
