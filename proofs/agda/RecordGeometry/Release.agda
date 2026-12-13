{-# OPTIONS --safe --cubical --guardedness #-}

module RecordGeometry.Release where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (Bool; false; true; not; false≢true; _⊕_; ⊕-comm; ⊕-assoc; ⊕-invol)
open import Cubical.Data.Empty.Base using (⊥)
import Cubical.Data.Empty as ⊥
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Nat.Order using (_≤_; _<_; ≤-refl; <-weaken)
open import Cubical.Data.Sigma.Base using (_×_)

-- Fix the old active set and the identity of the new signer. Extension
-- preserves the old history x and allows every independent new payload p.
module Extension (History Payload Old Current : Type₀)
                 (old : History → Old) (now : History → Payload → Current)
                 (add : Old → Payload → Current)
                 (update : ∀ x p → add (old x) p ≡ now x p) where

  -- Decoding gets only the current receipt. The fixed identity is free.
  Factor : {A : Type₀} → (History → A) → Type₀
  Factor {A} t = Σ[ f ∈ (Current → A) ] (∀ x p → f (now x p) ≡ t x)

  Return = Factor old

  tests : Return → {A : Type₀} → (t : Old → A) → Factor (λ x → t (old x))
  tests (undo , ok) t = (λ r → t (undo r)) , λ x p → cong t (ok x p)

  from-tests : ({A : Type₀} → (t : Old → A) → Factor (λ x → t (old x))) → Return
  from-tests all = all (λ r → r)

  -- One common left inverse is needed on reachable old receipts, even
  -- when the added payload varies. A separate inverse for each p is weaker.
  left-inverse : (r : Return) → ∀ x p → fst r (add (old x) p) ≡ old x
  left-inverse (undo , ok) x p = cong undo (update x p) ∙ ok x p

  from-left-inverse : (undo : Current → Old) →
                      (∀ x p → undo (add (old x) p) ≡ old x) → Return
  from-left-inverse undo ok = undo , λ x p → cong undo (sym (update x p)) ∙ ok x p

  Consistent : {A : Type₀} → (History → A) → Type₀
  Consistent t = ∀ x y p q → now x p ≡ now y q → t x ≡ t y

  necessary : ∀ {A} (t : History → A) → Factor t → Consistent t
  necessary t (f , ok) x y p q eq = sym (ok x p) ∙ cong f eq ∙ ok y q

  -- For the converse by collisions, supply an executable representative.
  -- This hypothesis is separate from having a common left inverse.
  sufficient : ((r : Current) → Σ[ x ∈ History ] Σ[ p ∈ Payload ] now x p ≡ r) →
               ∀ {A} (t : History → A) → Consistent t → Factor t
  sufficient pick t same = (λ r → t (fst (pick r))) , ok
    where
    ok : ∀ x p → t (fst (pick (now x p))) ≡ t x
    ok x p with pick (now x p)
    ... | y , q , eq = same y x q p eq

-- If a last entry can be cancelled with its token, pairwise exchange
-- lets the same token remove an earlier occurrence through any suffix.
module Fold (Receipt Entry Token : Type₀) (add : Receipt → Entry → Receipt)
            (exchange : ∀ r e f → add (add r e) f ≡ add (add r f) e)
            (token : Entry → Token) (erase : Receipt → Token → Receipt)
            (cancel : ∀ r e → erase (add r e) (token e) ≡ r) where

  fold : Receipt → List Entry → Receipt
  fold r [] = r
  fold r (e ∷ es) = fold (add r e) es

  last : ∀ r e es → fold (add r e) es ≡ add (fold r es) e
  last r e [] = refl
  last r e (f ∷ es) = cong (λ s → fold s es) (exchange r e f) ∙ last (add r f) e es

  remove : ∀ r e es → erase (fold (add r e) es) (token e) ≡ fold r es
  remove r e es = cong (λ s → erase s (token e)) (last r e es) ∙ cancel (fold r es) e

module Parity where
  -- The first two records remain intact. Only their public receipt changes.
  old : Bool × Bool → Bool
  old x = fst x ⊕ snd x

  now : Bool × Bool → Bool → Bool
  now x p = fst x ⊕ (snd x ⊕ p)

  module P = Extension (Bool × Bool) Bool Bool Bool old now _⊕_
                       (λ x p → sym (⊕-assoc (fst x) (snd x) p))

  exchange : ∀ r p q → (r ⊕ p) ⊕ q ≡ (r ⊕ q) ⊕ p
  exchange r p q = sym (⊕-assoc r p q) ∙ cong (r ⊕_) (⊕-comm p q) ∙ ⊕-assoc r q p

  no-return : P.Return → ⊥
  no-return undo = false≢true
    (P.necessary old undo (false , false) (false , true) false true refl)

  with-payload : ∀ r p → (r ⊕ p) ⊕ p ≡ r
  with-payload r p = ⊕-comm (r ⊕ p) p ∙ cong (p ⊕_) (⊕-comm r p) ∙ ⊕-invol p r

  module Issued = Fold Bool Bool Bool _⊕_ exchange (λ p → p) _⊕_ with-payload

-- A fixed order of k + 1 bits. Streams name words, but claim n exposes
-- only positions 0 through n + 1. All audits use one current receipt.
module Prefix where
  Bits = ℕ → Bool
  Claim : ℕ → Type₀
  Claim n = (i : ℕ) → i ≤ suc n → Bool

  claim : Bits → (n : ℕ) → Claim n
  claim x n i _ = x i

  mask : Bool → Bits → Bits
  mask b x i = b ⊕ x i

  Through : Bits → Bits → ℕ → Type₀
  Through x y zero = x zero ≡ y zero
  Through x y (suc n) = Through x y n × (x (suc n) ≡ y (suc n))

  private
    agree : ∀ u v → (not u ≡ v → ⊥) → u ≡ v
    agree false false _ = refl
    agree true true _ = refl
    agree false true f = ⊥.rec (f refl)
    agree true false f = ⊥.rec (f refl)

  -- Both orientations pass. Of all single flips, rejection of a flip in
  -- the last position of each prefix already suffices.
  module Audit (k : ℕ) (View : Type₀) (store : Bits → View)
               (test : View → (n : ℕ) → Claim n → Bool)
               (accept : ∀ y b n → n < k → test (store y) n (claim (mask b y) n) ≡ true)
               (reject : ∀ x z n → n < k → Through x z n → not (x (suc n)) ≡ z (suc n) →
                         test (store x) n (claim z n) ≡ false) where

    oriented : ∀ x z → x zero ≡ z zero →
               (∀ n → n < k → test (store x) n (claim z n) ≡ true) →
               ∀ m → m ≤ k → Through x z m
    oriented x z start pass zero _ = start
    oriented x z start pass (suc n) bound = prev ,
      agree (x (suc n)) (z (suc n)) λ flip →
        false≢true (sym (reject x z n bound prev flip) ∙ pass n bound)
      where
      prev = oriented x z start pass n (<-weaken bound)

    only-complement : ∀ x y → store x ≡ store y → Σ[ b ∈ Bool ] Through x (mask b y) k
    only-complement x y eq = b , oriented x (mask b y) start pass k ≤-refl
      where
      b = y zero ⊕ x zero
      start = sym (⊕-comm b (y zero) ∙ ⊕-invol (y zero) (x zero))
      pass : ∀ n → n < k → test (store x) n (claim (mask b y) n) ≡ true
      pass n bound = cong (λ v → test v n (claim (mask b y) n)) eq ∙ accept y b n bound
