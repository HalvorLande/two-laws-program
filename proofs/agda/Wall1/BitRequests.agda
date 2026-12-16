{-# OPTIONS --safe --without-K #-}

-- Independent yes/no questions about DIRECT evidence reachability.
-- Unlike an equality test, the request at coordinate i asks whether
-- some direct evidence program exists from a fixed index to the input.
module Wall1.BitRequests where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.SelfContainmentGenerativity using
  (Fin; fzero; fsuc; ¬_; ⊥; ⊥-elim; sym; trans; cong; _×_; _,_;
   _⊎_; inl; inr; _≤_; Injective; fin-inj-le)
open import LawV2.WeakeningMarginalProvenance using
  (fin-sum-to; fin-sum-from; fin-sum-to-from; fin-sum-from-to)
import Wall1.DirectedEvidence as D
open import Wall1.OpenNormalization hiding (cut)
open import Wall1.DirectedEvidence using (_↝_; _⊑_; cast; forward; map-R; prune; keep; skip)
import Wall1.FixedIndices as F

private
  variable
    n : Nat

Bits : Nat → Set
Bits n = Fin n → Bool

infix 4 _⊆_
_⊆_ : Bits n → Bits n → Set
v ⊆ w = ∀ i → v i ≡ true → w i ≡ true

private
  tail : Bits (suc n) → Bits n
  tail v i = v (fsuc i)

  leaf : Bool → Term zero
  leaf false = star
  leaf true = z

-- The last marker is always the neutral z, even for the empty vector.
B : Bits n → Term zero
B {zero} _ = z
B {suc n} v = R (leaf (v fzero)) (B (tail v))

private
  cut : ∀ (v : Bits n) a → contract a (B v) ≡ R a (B v)
  cut {zero} v a = refl
  cut {suc n} v a = refl

  nf-leaf : ∀ b → nf (leaf b) ≡ leaf b
  nf-leaf false = refl
  nf-leaf true = refl

normal : (v : Bits n) → nf (B v) ≡ B v
normal {zero} v = refl
normal {suc n} v rewrite nf-leaf (v fzero) | normal (tail v) = cut (tail v) _

live : (v : Bits n) → ¬ (B v ≈ star)
live {zero} v h with sound h
... | ()
live {suc n} v h with trans (sym (normal v)) (sound h)
... | ()

private
  write-leaf : ∀ i j → (i ≡ true → j ≡ true) → leaf i ↝ leaf j
  write-leaf false j h = forward _
  write-leaf true true h = cast same
  write-leaf true false h with h refl
  ... | ()

  read-leaf : ∀ i j → leaf i ⊑ leaf j → i ≡ true → j ≡ true
  read-leaf false j p ()
  read-leaf true true p e = refl
  read-leaf true false () e

  -- A skip would have to prune a whole R node out of a single bit.
  no-skip : ∀ {a b} i → R a b ⊑ leaf i → ⊥
  no-skip false ()
  no-skip true ()

  decode : ∀ (v w : Bits n) → B v ⊑ B w → v ⊆ w
  decode {zero} v w h ()
  decode {suc n} v w (skip h) = ⊥-elim (no-skip (w fzero) h)
  decode {suc n} v w (keep h k) fzero = read-leaf (v fzero) (w fzero) h
  decode {suc n} v w (keep h k) (fsuc i) = decode (tail v) (tail w) k i

preserves : (v w : Bits n) → v ⊆ w → B v ↝ B w
preserves {zero} v w h = cast same
preserves {suc n} v w h =
  map-R (write-leaf (v fzero) (w fzero) (h fzero))
        (preserves (tail v) (tail w) (λ i → h (fsuc i)))

reflects : (v w : Bits n) → B v ↝ B w → v ⊆ w
reflects v w h with prune h
... | p rewrite normal v | normal w = decode v w p

single : Fin n → Bits n
single fzero fzero = true
single fzero (fsuc j) = false
single (fsuc i) fzero = false
single (fsuc i) (fsuc j) = single i j

private
  diagonal : (i : Fin n) → single i i ≡ true
  diagonal fzero = refl
  diagonal (fsuc i) = diagonal i

  unique : (i j : Fin n) → single i j ≡ true → i ≡ j
  unique fzero fzero p = refl
  unique fzero (fsuc j) ()
  unique (fsuc i) fzero ()
  unique (fsuc i) (fsuc j) p = cong fsuc (unique i j p)

yes : (i : Fin n) (v : Bits n) → v i ≡ true → B (single i) ↝ B v
yes i v e = preserves (single i) v (λ j h → trans (sym (cong v (unique i j h))) e)

read : (i : Fin n) (v : Bits n) → B (single i) ↝ B v → v i ≡ true
read i v h = reflects (single i) v h i (diagonal i)

Answer : Set → Bool → Set
Answer P true = P
Answer P false = ¬ P

answers : (v : Bits n) (i : Fin n) → Answer (B (single i) ↝ B v) (v i)
answers v i with v i in e
... | true = yes i v e
... | false = λ h → absurd (trans (sym e) (read i v h))
  where
  absurd : false ≡ true → ⊥
  absurd ()

-- One substitution gives the entire answer vector at the same pair
-- of indices. The queries here address the specialized seed u itself.
fixed : (v : Bits n) →
        Σ (Sub 2 zero) λ σ →
        (sub σ F.x ≡ star) × (sub σ F.y ≡ star) ×
        ((i : Fin n) → Answer (B (single i) ↝ sub σ F.u) (v i))
fixed v = F.choose (B v) , (F.fixed-x (B v) , F.fixed-y (B v) , all)
  where
  all : ∀ i → Answer (B (single i) ↝ sub (F.choose (B v)) F.u) (v i)
  all i rewrite sym (composes F.test (images (B v) (λ ())) F.u) = answers v i

-- Count answer vectors without assuming function extensionality.
power : Nat → Nat
power zero = 1
power (suc n) = power n + power n

private
  cons : Bool → Bits n → Bits (suc n)
  cons h v fzero = h
  cons h v (fsuc i) = v i

  tag : Bool → Fin n → Fin n ⊎ Fin n
  tag false = inl
  tag true = inr

  pack : Bits n → Fin (power n)
  pack {zero} _ = fzero
  pack {suc n} v = fin-sum-to (tag (v fzero) (pack (tail v)))

  unpack : (n : Nat) → Fin (power n) → Bits n
  unpack zero _ ()
  unpack (suc n) j with fin-sum-from {power n} {power n} j
  ... | inl k = cons false (unpack n k)
  ... | inr k = cons true (unpack n k)

  back-code : ∀ n j → pack (unpack n j) ≡ j
  back-code zero fzero = refl
  back-code (suc n) j with fin-sum-from {power n} {power n} j
                         | fin-sum-to-from {power n} {power n} j
  ... | inl k | e rewrite back-code n k = e
  ... | inr k | e rewrite back-code n k = e

  back-bit : (v : Bits n) → ∀ i → unpack n (pack v) i ≡ v i
  back-bit {zero} v ()
  back-bit {suc n} v i rewrite fin-sum-from-to (tag (v fzero) (pack (tail v)))
    with v fzero in e | i
  ... | false | fzero = sym e
  ... | true | fzero = sym e
  ... | false | fsuc j = back-bit (tail v) j
  ... | true | fsuc j = back-bit (tail v) j

  pack-cong : (v w : Bits n) → (∀ i → v i ≡ w i) → pack v ≡ pack w
  pack-cong {zero} v w e = refl
  pack-cong {suc n} v w e rewrite e fzero | pack-cong (tail v) (tail w) (λ i → e (fsuc i)) = refl

  consistent : ∀ P h k → Answer P h → Answer P k → h ≡ k
  consistent P false false a b = refl
  consistent P false true a b = ⊥-elim (a b)
  consistent P true false a b = ⊥-elim (b a)
  consistent P true true a b = refl

-- Any implementation whose only changing input to later queries is a
-- finite record needs 2^n states if all vectors are realized. A record
-- of precisely that size always suffices for n decidable questions.
module Capacity (n : Nat) (request : Fin n → Term zero → Set) where
  record Service (k : Nat) : Set where
    field
      save : Term zero → Fin k
      query : Fin k → Bits n
      correct : ∀ t i → Answer (request i t) (query (save t) i)
  open Service

  -- Restrict correctness to the realizing inputs themselves. The
  -- encoder may even inspect v, including the original choice history.
  lower-on : (view : Bits n → Term zero) →
             (∀ v i → Answer (request i (view v)) (v i)) →
             ∀ {k} (save′ : Bits n → Fin k) (query′ : Fin k → Bits n) →
             (∀ v i → Answer (request i (view v)) (query′ (save′ v) i)) → power n ≤ k
  lower-on view realizes {k} save′ query′ ok = fin-inj-le code inj
    where
    code : Fin (power n) → Fin k
    code j = save′ (unpack n j)
    exact : ∀ j i → unpack n j i ≡ query′ (code j) i
    exact j i = consistent (request i (view (unpack n j))) _ _
                (realizes (unpack n j) i) (ok (unpack n j) i)
    inj : Injective code
    inj {j} {l} eq = trans (sym (back-code n j)) (trans
      (pack-cong (unpack n j) (unpack n l)
        (λ i → trans (exact j i)
                (trans (cong (λ c → query′ c i) eq) (sym (exact l i)))))
      (back-code n l))

  lower : ((v : Bits n) → Σ (Term zero) λ t → ∀ i → Answer (request i t) (v i)) →
          ∀ {k} → Service k → power n ≤ k
  lower covers s = lower-on (λ v → fst (covers v)) (λ v → snd (covers v))
    (λ v → save s (fst (covers v))) (query s) (λ v → correct s (fst (covers v)))

  upper : (∀ i t → D.Dec (request i t)) → Service (power n)
  upper decide = record { save = λ t → pack (bits t) ; query = unpack n ; correct = law }
    where
    bits : Term zero → Bits n
    bits t i with decide i t
    ... | inl _ = true
    ... | inr _ = false
    valid : ∀ t i → Answer (request i t) (bits t i)
    valid t i with decide i t
    ... | inl yes = yes
    ... | inr no = no
    law : ∀ t i → Answer (request i t) (unpack n (pack (bits t)) i)
    law t i rewrite back-bit (bits t) i = valid t i

module Exact (n : Nat) where
  module C = Capacity n (λ i t → B (single i) ↝ t)

  lower : ∀ {k} → C.Service k → power n ≤ k
  lower = C.lower (λ v → B v , answers v)

  upper : C.Service (power n)
  upper = C.upper (λ i t → D.decide (B (single i)) t)
