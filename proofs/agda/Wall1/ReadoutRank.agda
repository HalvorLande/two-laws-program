{-# OPTIONS --safe --without-K #-}

-- Exact number of classes of checked payload expressions, measured
-- by the constructor congruence of ReturnSyntax. No quotient type,
-- proof irrelevance or equality between derivations is assumed.
module Wall1.ReadoutRank where

open import Wall1.ReturnSyntax
open import Wall1.ReadoutLiteral
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (_+_)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import LawV2.SelfContainmentGenerativity using
  (Fin; fzero; fsuc; _≤_; _<_; z≤n; s≤s; fin-inj-le; Injective; cong; trans; sym; subst)
open import LawV2.WeakeningMarginalProvenance using (+-comm)

private variable
  m n k : Nat
  p q : Policy
  e f : Expr

-- Two named constants first, then the n locals in de Bruijn order.
Code : Nat → Set
Code n = Fin (2 + n)

index : Fin n → Nat
index fzero = zero
index (fsuc i) = suc (index i)

lookup : (i : Fin n) → Var (inputs n) (index i) A
lookup {suc n} fzero = here {A = A}
lookup {suc n} (fsuc i) = there {A = A} (lookup i)

bounded : ∀ {i} → i < n → Fin n
bounded {suc n} {zero} _ = fzero
bounded {suc n} {suc i} (s≤s h) = fsuc (bounded h)

number : ∀ {i} (d : i < n) → index (bounded d) ≡ i
number {suc n} {zero} _ = refl
number {suc n} {suc i} (s≤s h) = cong suc (number h)

index-inj : Injective (index {n})
index-inj {x = fzero} {fzero} _ = refl
index-inj {x = fzero} {fsuc _} ()
index-inj {x = fsuc _} {fzero} ()
index-inj {x = fsuc i} {fsuc j} p = cong fsuc (index-inj {x = i} {j} (drop p))
  where
  drop : ∀ {i j} → suc i ≡ suc j → i ≡ j
  drop refl = refl

atom : Code n → Expr
atom fzero = v
atom (fsuc fzero) = w
atom (fsuc (fsuc i)) = local (index i)

available : ∀ (c : Code n) → Der p Γ (inputs n) (atom c) A
available fzero = call (old last) done
available (fsuc fzero) = call last done
available (fsuc (fsuc i)) = var (lookup i)

stable : ∀ (c : Code n) → pick (atom c) ≡ atom c
stable fzero = refl
stable (fsuc fzero) = refl
stable (fsuc (fsuc i)) = refl

separate : Injective (atom {n})
separate {x = fzero} {fzero} _ = refl
separate {x = fzero} {fsuc fzero} ()
separate {x = fzero} {fsuc (fsuc _)} ()
separate {x = fsuc fzero} {fzero} ()
separate {x = fsuc fzero} {fsuc fzero} _ = refl
separate {x = fsuc fzero} {fsuc (fsuc _)} ()
separate {x = fsuc (fsuc _)} {fzero} ()
separate {x = fsuc (fsuc _)} {fsuc fzero} ()
separate {x = fsuc (fsuc i)} {fsuc (fsuc j)} h = cong fsuc
  (cong fsuc (index-inj {x = i} {j} (drop h)))
  where
  drop : ∀ {i j} → local i ≡ local j → i ≡ j
  drop refl = refl

canonical : ∀ (i j : Code n) → atom i ≈ atom j → i ≡ j
canonical i j eq = separate {x = i} {j}
  (trans (sym (stable i)) (trans (preserved eq) (stable j)))

locate : Input n e → Σ (Code n) (λ i → atom i ≡ e)
locate left = fzero , refl
locate right = fsuc fzero , refl
locate (formal h) = fsuc (fsuc (bounded h)) , cong local (number h)

-- The derivation is used to prove totality of the classifier. Its
-- value depends only on the expression's surviving method.
record Term (p : Policy) (n : Nat) : Set where
  constructor term
  field
    raw : Expr
    typed : Der p Γ (inputs n) raw A
open Term public

decode : Code n → Term p n
decode c = term (atom c) (available c)

classify : (t : Term p n) → Σ (Code n) (λ i → atom i ≡ pick (raw t))
classify t = locate (First.proj₁ (selects (typed t)))
  where module First = LawV2.SelfContainmentGenerativity._×_

rank : Term p n → Code n
rank t = Agda.Builtin.Sigma.fst (classify t)

points : (t : Term p n) → atom (rank t) ≡ pick (raw t)
points t = Agda.Builtin.Sigma.snd (classify t)

represents : (t : Term p n) → raw t ≈ atom (rank t)
represents t = chain (Found.proj₂ (selects (typed t)))
  (subst (λ a → pick (raw t) ≈ a) (sym (points t)) same)
  where module Found = LawV2.SelfContainmentGenerativity._×_

unique : ∀ (t : Term p n) i → raw t ≈ atom i → rank t ≡ i
unique t i h = canonical (rank t) i (chain (back (represents t)) h)

onto : ∀ (p : Policy) (i : Code n) → rank (decode {p = p} i) ≡ i
onto p i = unique (decode {p = p} i) i same

-- Even different policies can be compared using the same labels.
sound : ∀ (t : Term p n) (u : Term q n) → raw t ≈ raw u → rank t ≡ rank u
sound t u h = unique t (rank u) (chain h (represents u))

exact : ∀ (t : Term p n) (u : Term q n) → rank t ≡ rank u → raw t ≈ raw u
exact t u h = chain (represents t)
  (subst (λ a → atom a ≈ raw u) (sym h) (back (represents u)))

-- A recorder may use the full syntax, the derivation, or both.
-- It need not identify equivalent inputs. It need only reflect
-- equality of its records back to equality of the answers.
minimum : (save : Term p n → Fin k) →
          (∀ t u → save t ≡ save u → raw t ≈ raw u) → n + 2 ≤ k
minimum {p} {n} {k} save ok = subst (λ a → a ≤ k) (+-comm 2 n)
  (fin-inj-le (λ i → save (decode i))
    (λ {i} {j} e → canonical i j (ok (decode i) (decode j) e)))

-- When the record is also invariant, factorization through rank is
-- unique pointwise and the induced map on canonical codes is injective.
module Recorder {X : Set} (save : Term p n → X)
                (invariant : ∀ t u → raw t ≈ raw u → save t ≡ save u) where
  read : Code n → X
  read i = save (decode i)

  factors : ∀ t → save t ≡ read (rank t)
  factors t = invariant t (decode (rank t)) (represents t)

  forced : (f : Code n → X) → (∀ t → save t ≡ f (rank t)) → ∀ i → read i ≡ f i
  forced f eq i = trans (eq (decode i)) (cong f (onto _ i))

  injective : (∀ t u → save t ≡ save u → raw t ≈ raw u) → Injective read
  injective h {i} {j} e = canonical i j (h (decode i) (decode j) e)
