{-# OPTIONS --safe --without-K #-}

-- If the same finite list of fields must support any precommitted
-- direct program, some field must be the hidden argument itself.
module Wall1.UniversalFields where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; suc; zero)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.SelfContainmentGenerativity using
  (Fin; fzero; fsuc; _⊎_; inl; inr; ¬_; ⊥; ⊥-elim; sym; trans; cong; Injective; fin-inj-le)
open import Wall1.OpenNormalization
open import Wall1.DirectedEvidence using (Dec)
open import Wall1.TerminalRecovery using (U)
open import Wall1.UnitFactors
open import Wall1.RetentionView using (equal)
open import Wall1.ReplyGrammar
open import Wall1.RetainedField
open import Wall1.PrefixRecord using (tower; tower-inj; num; num-inj)
import Wall1.FixedIndices as F
import Wall1.ReverseOrder as O

private
  variable
    n : Nat

  -- Terms with a single variable as the whole right child.
  goal : Live → Form
  goal a = up (fork (pad a) eye)

  apart : Injective goal
  apart refl = refl

  -- The nonessential call precedes the required one.
  obtained : ∀ a → Ready (goal a)
  obtained a = hit (push a begin)

  Has : (Fin n → U) → Set
  Has {n} C = Σ (Fin n) λ i → form (C i) ≡ up eye

  check : (n : Nat) (C : Fin n → U) → Dec (Has C)
  check zero C = inr (λ { (() , _) })
  check (suc n) C with equal (form (C fzero)) (up eye)
  ... | inl p = inl (fzero , p)
  ... | inr no with check n (λ i → C (fsuc i))
  ...   | inl (i , e) = inl (fsuc i , e)
  ...   | inr r = inr (λ { (fzero , e) → no e ; (fsuc i , e) → r (i , e) })

module Family {n : Nat} (C : Fin n → U) where
  open Record C

  Covers : Program → Set
  Covers h = Σ (Recipe (Fin n)) λ a → Valid a h

  sufficient′ : (Σ (Fin n) λ i → form (C i) ≡ up eye) → ∀ h → Covers h
  sufficient′ (i , p) h = alone i (F.pattern-of h) , raw-enough i p h

  private
    Field : Form → Set
    Field v = Σ (Fin n) λ i → form (C i) ≡ v

    leaf : ∀ a → gen a ≡ up eye → Has C
    leaf (get i) e = i , e
    leaf (pair a b) e with gen b in d
    ... | pt = leaf a e
    ... | up t with gen a
    ...   | pt = ⊥-elim (bad e)
      where
      bad : ∀ {b} → ¬ (up (pad b) ≡ up eye)
      bad ()
    ...   | up s = ⊥-elim (bad e)
      where
      bad : ∀ {a b} → ¬ (up (fork a b) ≡ up eye)
      bad ()

    -- The final node is copied as a whole, or its right input
    -- supplies the variable. Beta steps just skip an empty right input.
    last : ∀ t a → gen a ≡ goal t → Has C ⊎ Field (goal t)
    last t (get i) e = inr (i , e)
    last t (pair a b) e with gen b in d
    ... | pt = last t a e
    ... | up r with gen a
    ...   | pt = ⊥-elim (bad e)
      where
      bad : ∀ {b} → ¬ (up (pad b) ≡ goal t)
      bad ()
    ...   | up s = inl (leaf b (trans d (right e)))
      where
      right : ∀ {a b} → up (fork a b) ≡ goal t → up b ≡ up eye
      right refl = refl

    realize′ : ∀ t → Σ Program λ h → form (F.pattern-of h) ≡ goal t
    realize′ t = realize (obtained t)

    hit-one : ∀ t → Covers (fst (realize′ t)) → Has C ⊎ Field (goal t)
    hit-one t (a , valid) = last t a (trans (matches a (fst (realize′ t)) valid) (snd (realize′ t)))

  -- Already n+1 specified programs suffice. No selected recipe
  -- needs to handle a second program.
  finite : (∀ i → Covers (fst (realize′ (tower (num {suc n} i))))) →
           Σ (Fin n) λ i → form (C i) ≡ up eye
  finite serve with check n C
  ... | inl hit′ = hit′
  ... | inr no = ⊥-elim (O.absurd (fin-inj-le pick inj))
    where
    find : ∀ i → Field (goal (tower (num {suc n} i)))
    find i with hit-one (tower (num i)) (serve i)
    ... | inl h = ⊥-elim (no h)
    ... | inr r = r
    pick : Fin (suc n) → Fin n
    pick i = fst (find i)
    inj : Injective pick
    inj {i} {j} e = num-inj (tower-inj (apart (trans (sym (snd (find i)))
      (trans (cong (λ k → form (C k)) e) (snd (find j))))))

  necessary′ : (∀ h → Covers h) → Σ (Fin n) λ i → form (C i) ≡ up eye
  necessary′ all = finite (λ i → all (fst (realize′ (tower (num i)))))
