{-# OPTIONS --safe --without-K #-}

-- Exact threshold for finite ambiguity at ONE fixed ordered pair
-- of indices, for the constant-Unit, point-input observation.
module Wall1.EndpointCapacity where

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.SelfContainmentGenerativity using
  (Fin; fzero; fsuc; Injective; fin-inj-le; ¬_; ⊥; ⊥-elim; cong; trans; sym;
   _≤_; z≤n; s≤s; ≤-refl; inl; inr)
open import Wall1.OpenNormalization
open import Wall1.DirectedEvidence
open import Wall1.TerminalRecovery using (U; split)
open import Wall1.PointObservation using (reply)
open import Wall1.SeedProgram using (choose; proof; steps; calls; result; respects-input)
open import Wall1.AmbiguityFamily
open import Wall1.TiedEvidence using (Move)
import Wall1.NecessaryCall as N
import Wall1.AtomCover as A
import Wall1.FixedIndices as F
import Wall1.ContextualReceipt as C
import Wall1.ObservedProgram as P
import Wall1.ReverseOrder as O
open C.Verification using (forget)

private
  variable
    n k : Nat
    a b : Term n
    p q : U

-- One program is fixed first. A finite list may depend on both later
-- indices. Membership means equality up to the constructor congruence.
Menu : ∀ {n} {a b : Term n} → a ↝ b → U → U → Nat → Set
Menu {n} {a} {b} h p q k = Σ (Fin k → U) λ answers →
  (σ : Sub n zero) → sub σ a ≈ p → sub σ b ≈ q →
  Σ (Fin k) λ j → answers j ≈ reply (reindex σ h)

Finite : a ↝ b → Set
Finite h = ∀ p q → Σ Nat (Menu h p q)

-- If the target is already the point, conversion alone suffices.
-- Otherwise every possible seed occurs in the target tree.
one : ∀ a b → Move a b → Σ (Move a b) Finite
one a b h with decide (sub forget b) star
... | inl g = cast (join e (back f)) , (λ p q → 1 , (λ _ → star) , (λ _ _ _ → fzero , same))
  where
  f = cycle g (forward _)
  e = cycle (then-do h g) (forward _)
... | inr no = proof plan , cover
  where
  plan = choose a b h
  cover : Finite (proof plan)
  cover p q with A.seeds b (λ e → no (cast e)) q
  ... | k , list , lookup = k , (λ i → steps (calls plan) (list i) star) , find
    where
    find : ∀ σ → sub σ (sub forget a) ≈ p → sub σ (sub forget b) ≈ q →
           Σ (Fin k) λ j → steps (calls plan) (list j) star ≈ reply (reindex σ (proof plan))
    find σ _ e with lookup σ e
    ... | j , value = j , join (respects-input (calls plan) value same)
                                   (back (identical (result plan σ)))

-- Basic finite indexing, shared by the sharp finite and infinite bounds.
num : Fin n → Nat
num fzero = zero
num (fsuc i) = suc (num i)

private
  inject : ∀ {k} → Injective (num {k})
  inject {x = fzero} {fzero} e = refl
  inject {x = fsuc i} {fsuc j} e = cong fsuc (inject (pred e))
    where
    pred : ∀ {a b} → suc a ≡ suc b → a ≡ b
    pred refl = refl

  below : ∀ {n} (i : Fin (suc n)) → num i ≤ n
  below fzero = z≤n
  below {suc n} (fsuc i) = s≤s (below i)

  not-pt : ∀ i → ¬ (Y i ≈ star)
  not-pt zero e with sound e
  ... | ()
  not-pt (suc n) e with split e
  ... | l LawV2.SelfContainmentGenerativity., _ = not-pt n l

  live : ∀ n i → i ≤ n → N.Live (sigma n i)
  N.cleared (live n i h) = same
  N.present (live n i h) e = not-pt i (join (back (seed n i h)) e)

-- Same open pair x,y for EVERY n. No choice of direct program reduces
-- the minimum at the tied pair Y(n),Y(n).
lower : (h : x ↝ y) → ∀ n k → Menu h (Y n) (Y n) k → suc n ≤ k
lower h n k (list , cover) = fin-inj-le pick apart
  where
  view : Fin (suc n) → Sub 1 zero
  view i = sigma n (num i)
  at′ : (i : Fin (suc n)) → Σ (Fin k) λ j → list j ≈ reply (reindex (view i) h)
  at′ i = cover (view i) (left n (num i) (below i)) (right n (num i) (below i))
  pick : Fin (suc n) → Fin k
  pick i = fst (at′ i)
  fail : ∀ i j → pick i ≡ pick j → ¬ (sub (view i) u ≈ sub (view j) u) → ⊥
  fail i j eq diff = N.Compare.separates (view i) (view j)
    (live n (num i) (below i)) (live n (num j) (below j)) h diff
    (join (back (snd (at′ i))) (join (identical (cong list eq)) (snd (at′ j))))
  apart : Injective pick
  apart {i} {j} eq with decide (sub (view i) u) (sub (view j) u) | decide (sub (view j) u) (sub (view i) u)
  ... | inl a | inl b = inject (distinct (num i) (num j)
    (join (back (seed n (num i) (below i))) (join (cycle a b) (seed n (num j) (below j)))))
  ... | inr no | _ = ⊥-elim (fail i j eq (λ e → no (cast e)))
  ... | _ | inr no = ⊥-elim (fail i j eq (λ e → no (cast (back e))))

-- Enumerate just the distinct subtrees of Y(n). The direct witness
-- uses u once. Its value after the observation is R(*,u).
private
  normal : ∀ i → nf (Y i) ≡ Y i
  normal zero = refl
  normal (suc zero) = refl
  normal (suc (suc i)) rewrite normal (suc i) = refl

  last : ∀ n → Σ (Fin (suc n)) λ j → num j ≡ n
  last zero = fzero , refl
  last (suc n) with last n
  ... | j , e = fsuc j , cong suc e

  widen : Fin n → Fin (suc n)
  widen fzero = fzero
  widen (fsuc i) = fsuc (widen i)

  widen-num : ∀ (i : Fin n) → num (widen i) ≡ num i
  widen-num fzero = refl
  widen-num (fsuc i) = cong suc (widen-num i)

  branch : ∀ n {v} → v A.⊲ Y n → Σ (Fin (suc n)) λ j → Y (num j) ≡ v
  branch zero A.here = fzero , refl
  branch (suc n) A.here with last (suc n)
  ... | j , e = j , cong Y e
  branch (suc n) (A.left h) with branch n h
  ... | j , e = widen j , trans (cong Y (widen-num j)) e
  branch (suc n) (A.right h) with branch n h
  ... | j , e = widen j , trans (cong Y (widen-num j)) e

  subtree : ∀ n σ → sub σ y ≈ Y n → nf (sub σ u) A.⊲ Y n
  subtree n σ e = replace′ (normal n) (A.subtree y (Y n) (not-pt n) σ e)
    where
    replace′ : ∀ {a b t} → a ≡ b → t A.⊲ a → t A.⊲ b
    replace′ refl h = h

upper : ∀ n → Menu N.example (Y n) (Y n) (suc n)
upper n = (λ i → R star (Y (num i))) , pick
  where
  pick : ∀ σ → sub σ x ≈ Y n → sub σ y ≈ Y n →
         Σ (Fin (suc n)) λ j → R star (Y (num j)) ≈ reply (reindex σ N.example)
  pick σ _ e with branch n (subtree n σ e)
  ... | j , g = j , join (under same (join (identical g) (back (reduces (sub σ u)))))
    (back (identical (trans (P.actual (reindex σ N.example)) (P.naturality σ N.example star))))

-- With two late operations even ONE fixed pair has no finite menu.
two : (h : F.x ↝ F.y) → ∀ k → ¬ Menu h star star k
two h k (list , cover) = O.absurd (fin-inj-le pick apart)
  where
  at′ : (i : Fin (suc k)) → Σ (Fin k) λ j → list j ≈ F.response h (P.tower (num i))
  at′ i = cover (F.choose (P.tower (num i))) same same
  pick : Fin (suc k) → Fin k
  pick i = fst (at′ i)
  apart : Injective pick
  apart {i} {j} e = inject (P.distinct (num i) (num j)
    (F.reflects h _ _ (join (back (snd (at′ i))) (join (identical (cong list e)) (snd (at′ j))))))
