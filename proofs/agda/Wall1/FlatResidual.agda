{-# OPTIONS --safe --without-K #-}

module Wall1.FlatResidual where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.SelfContainmentGenerativity
  using (⊥; ⊥-elim; ¬_; ⊤; tt; _×_; _,_; _⊎_; inl; inr; cong; sym; trans; subst
        ; _≤_; z≤n; s≤s; ≤-refl; ≤-trans; _<_; Fin; fzero; fsuc; fin-inj-le)

open import Wall1.FlatHistory
import Wall1.DiscreteGrowth as D

private variable
  h k c d : Word
  s t : State
  a b : Seal
  n : Nat

-- Supply the same fresh choice at each comparison. The two forced
-- components still distinguish any equal-length records.
scan : State → Nat → List Seal
scan s zero = []
scan s (suc n) = issue s false ∷ scan (push s false) n

fits : ∀ s n → Legal s (scan s n)
fits s zero = tt
fits s (suc n) = refl , fits (push s false) n

private
  cancel : ∀ {i j} → suc i ≡ suc j → i ≡ j
  cancel refl = refl

  -- Before the cursor resets, the public audit observations read
  -- exactly the remaining suffix, one entry per legal extension.
  read-out : size c ≡ size d →
    Legal (state k d) (scan (state h c) (size c)) → c ≡ d
  read-out {c = []} {[]} _ _ = refl
  read-out {c = x ∷ c} {y ∷ d} p (a , rest) with cong audit a
  ... | refl = cong (x ∷_) (read-out {c} {d} {k = false ∷ _} {h = false ∷ _} (cancel p) rest)

  bound : Word → Word → Nat
  bound h [] = suc (suc (size h))
  bound h (_ ∷ c) = suc (bound (false ∷ h) c)

  -- Wait for the reset, then read all of the enlarged tape.
  reveal : size h ≡ size k → size c ≡ size d →
    Legal (state k d) (scan (state h c) (bound h c)) → h ≡ k
  reveal {h} {k} {[]} {[]} p _ (_ , rest) =
    cong pop (read-out {false ∷ h} {false ∷ k} {false ∷ k} {false ∷ h} (cong suc p) rest)
  reveal {h} {k} {x ∷ c} {y ∷ d} p q (_ , rest) =
    cong pop (reveal {false ∷ h} {false ∷ k} {c} {d} (cong suc p) (cancel q) rest)

-- The schedule depends on depth alone.
sync : size h ≡ size k → size (cursor (load h)) ≡ size (cursor (load k))
sync {[]} {[]} _ = refl
sync {x ∷ h} {y ∷ k} p with load h | load k | sync {h} {k} (cancel p) | retained h | retained k
... | state u [] | state v [] | q | refl | refl = p
... | state u (_ ∷ c) | state v (_ ∷ d) | q | _ | _ = cancel q

window : Word → Nat
window h = bound h (cursor (load h))

reflection : size h ≡ size k → Legal (load k) (scan (load h) (window h)) → h ≡ k
reflection {h} {k} e p with load h | load k | retained h | retained k | sync {h} {k} e
... | state _ c | state _ d | refl | refl | q = reveal {h} {k} {c} {d} e q p

distinguish : size h ≡ size k → ¬ (h ≡ k) →
  Σ (List Seal) (λ xs → Legal (load h) xs × (¬ Legal (load k) xs))
distinguish {h} {k} p no = scan (load h) (window h) , fits _ _ ,
  (λ q → no (reflection {h} {k} p q))

-- Even after an arbitrary number of later decisions this experiment
-- still works. Later decisions on the two sides can differ.
grow : Word → Word → Word
grow h [] = h
grow h (x ∷ xs) = grow (x ∷ h) xs

longer : ∀ xs ys → size h ≡ size k → size xs ≡ size ys →
         size (grow h xs) ≡ size (grow k ys)
longer [] [] p q = p
longer (x ∷ xs) (y ∷ ys) p q =
  longer {x ∷ _} {y ∷ _} xs ys (cong suc p) (cancel q)

recover : ∀ xs ys → size xs ≡ size ys → grow h xs ≡ grow k ys → h ≡ k
recover [] [] p e = e
recover (x ∷ xs) (y ∷ ys) p e = cong pop (recover {x ∷ _} {y ∷ _} xs ys (cancel p) e)

permanent : size h ≡ size k → ¬ (h ≡ k) → ∀ xs ys → size xs ≡ size ys →
  Σ (List Seal) (λ us → Legal (load (grow h xs)) us × (¬ Legal (load (grow k ys)) us))
permanent {h} {k} p no xs ys q = distinguish {grow h xs} {grow k ys}
  (longer {h} {k} xs ys p q) (λ e → no (recover {h} {k} xs ys q e))
