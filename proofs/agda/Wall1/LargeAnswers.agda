{-# OPTIONS --safe --without-K #-}

-- The equality questions, including their adaptive branches, are
-- fixed before choosing a section. A single section makes the entire
-- transcript independent of the live argument.
module Wall1.LargeAnswers where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import LawV2.SelfContainmentGenerativity using
  (¬_; ⊥; ⊥-elim; inl; inr; cong; sym; trans; subst; _≤_; _<_; z≤n; s≤s; ≤-trans)
open import Wall1.OpenNormalization
open import Wall1.AdaptiveChecks using (Live; Hit; test; Tree; stop; branch; path)
open import Wall1.DirectedEvidence using (size; use; then-do)
open import Wall1.ObservedProgram using (run)
open import Wall1.TerminalRecovery using (_[_])
open import Wall1.BlindRecovery using (value; special)
import Wall1.UseSection as S
import Wall1.ReverseOrder as O
import Wall1.PositiveSolver as P

private
  variable
    k : Nat

  extra : ∀ i j → i ≤ i + j
  extra zero j = z≤n
  extra (suc i) j = s≤s (extra i j)

  live : ∀ {i} t → i < size (nf t) → Live t
  live {i} t h e = impossible (subst (i <_) (cong size (sound e)) h)
    where
    impossible : ¬ (i < zero)
    impossible ()

-- A cutoff in the size of normalized answers, with the unique
-- transcript above it. Questions off this path need no inspection.
record Tail (q : Tree k) : Set where
  constructor tail
  field
    limit : Nat
    common : List Bool
    beyond : ∀ t → limit < size (nf t) → path q t ≡ common
open Tail public

private
  always : ∀ A B (s t : Tree k) → (∀ p → Hit A B p) → Tail s → Tail (branch A B s t)
  always A B s t yes r = tail (limit r) (true ∷ common r) proof
    where
    proof : ∀ p → limit r < size (nf p) → path (branch A B s t) p ≡ true ∷ common r
    proof p h with test A B p
    ... | inl _ = cong (true ∷_) (beyond r p h)
    ... | inr no = ⊥-elim (no (yes p))

  eventually-no : ∀ A B (s t : Tree k) m →
                  (∀ p → m < size (nf p) → ¬ Hit A B p) → Tail t → Tail (branch A B s t)
  eventually-no A B s t m no r = tail (m + limit r) (false ∷ common r) proof
    where
    proof : ∀ p → (m + limit r) < size (nf p) → path (branch A B s t) p ≡ false ∷ common r
    proof p h with test A B p
    ... | inl yes = ⊥-elim (no p (≤-trans (s≤s (extra m (limit r))) h) yes)
    ... | inr _ = cong (false ∷_) (beyond r p (≤-trans (s≤s (O.pad m (limit r))) h))

  outside : ∀ {A B} (a : P.Answer A B) t → size (P.Answer.value a) < size (nf t) →
            ¬ Hit A B t
  outside a t h yes =
    O.absurd (subst (size (P.Answer.value a) <_)
      (cong size (P.Answer.unique a t (live t h) yes)) h)

stable-path : (q : Tree k) → Tail q
stable-path stop = tail zero [] (λ _ _ → refl)
stable-path (branch A B s t) with P.classify A B
... | P.universal yes = always A B s t yes (stable-path s)
... | P.absent no = eventually-no A B s t zero (λ p h → no p (live p h)) (stable-path t)
... | P.single a = eventually-no A B s t (size (P.Answer.value a)) (outside a) (stable-path t)

-- One initial use, then n calls at the same argument with constant
-- index. All are derived sections satisfying UseSection.compute.
repeated : Nat → S.Section
repeated zero = use first z
repeated (suc n) = then-do (repeated n) (use neutral z)

private
  grows : ∀ (a b : Term zero) → ¬ (b ≡ star) → size a < size (contract a b)
  grows a star h = ⊥-elim (h refl)
  grows a z h = s≤s (extra _ _)
  grows a (R _ _) h = s≤s (extra _ _)


  bound : ∀ n t → Live t → n < size (nf (run (repeated n) star [ t ]))
  bound zero t h = grows star (nf t) (λ e → h (complete t star e))
  bound (suc n) t h = ≤-trans (s≤s (bound n t h))
    (grows (nf (run (repeated n) star [ t ])) (nf t) (λ e → h (complete t star e)))

large : ∀ n t → Live t → n < size (nf (value (repeated n) t))
large n t h rewrite special (repeated n) t = bound n t h

-- The queries are chosen first, then the section, then any two live
-- inputs. The conclusion concerns the complete sequence of answers.
blind : (q : Tree k) → Σ S.Section λ h → ∀ p r → Live p → Live r →
        path q (value h p) ≡ path q (value h r)
blind q = repeated (limit result) , proof
  where
  result = stable-path q
  section = repeated (limit result)
  proof : ∀ p r → Live p → Live r → path q (value section p) ≡ path q (value section r)
  proof p r l m = trans (beyond result _ (large (limit result) p l))
                         (sym (beyond result _ (large (limit result) r m)))

pair : (q : Tree k) → Σ S.Section λ h →
       path q (value h z) ≡ path q (value h (R star z))
pair q with blind q
... | h , same-path = h , same-path z (R star z) left right
  where
  left : Live z
  left e with sound e
  ... | ()
  right : Live (R star z)
  right e with sound e
  ... | ()
