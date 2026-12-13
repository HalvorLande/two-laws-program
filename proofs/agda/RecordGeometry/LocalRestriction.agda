{-# OPTIONS --safe --cubical --guardedness #-}

module RecordGeometry.LocalRestriction where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (Bool; true; false; not; false≢true; _⊕_; ⊕-comm; ⊕-assoc; ⊕-invol; not≢const)
open import Cubical.Data.Empty.Base using (⊥)
import Cubical.Data.Empty as ⊥
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)

private
  cancel : ∀ b u v → (b ⊕ u) ⊕ (b ⊕ v) ≡ u ⊕ v
  cancel b u v = cong (_⊕ (b ⊕ v)) (⊕-comm b u)
               ∙ sym (⊕-assoc u b (b ⊕ v)) ∙ cong (u ⊕_) (⊕-invol b v)

module Peers (I : Type₀) (anchor : I) where
  Bits = I → Bool

  mask : Bool → Bits → Bits
  mask b x i = b ⊕ x i

  complement : Bits → Bits
  complement = mask true

  -- Canonical receipt relative to one peer. Its anchor coordinate is fixed.
  relative : Bits → Bits
  relative x = mask (x anchor) x

  anchor-zero : ∀ x → relative x anchor ≡ false
  anchor-zero x with x anchor
  ... | false = refl
  ... | true = refl

  all-normalized : ∀ x → x anchor ≡ false → relative x ≡ x
  all-normalized x p = cong (λ b → mask b x) p

  sufficient : ∀ x i j → relative x i ⊕ relative x j ≡ x i ⊕ x j
  sufficient x i j = cancel (x anchor) (x i) (x j)

  invariant : ∀ x → relative (complement x) ≡ relative x
  invariant x = funExt (λ i → cancel true (x anchor) (x i))

  -- Even on just this pair of possible worlds no single bit can be read.
  hidden : ∀ x i (read : Bits → Bool) → read (relative x) ≡ x i →
           read (relative (complement x)) ≡ complement x i → ⊥
  hidden x i read p q = not≢const (x i) (sym q ∙ cong read (invariant x) ∙ p)

  private
    cases : ∀ b x y → y ≡ mask b x → (x ≡ y) ⊎ (y ≡ complement x)
    cases false x y p = inl (sym p)
    cases true x y p = inr p

  -- compare can include any local restriction followed by a pair test.
  -- No fresh inputs from either peer are available to it.
  module Exact (View : Type₀) (store : Bits → View)
               (compare : View → I → I → Bool)
               (ok : ∀ x i j → compare (store x) i j ≡ x i ⊕ x j) where

    same : ∀ x y → store x ≡ store y → ∀ i j → x i ⊕ x j ≡ y i ⊕ y j
    same x y p i j = sym (ok x i j) ∙ cong (λ v → compare v i j) p ∙ ok y i j

    factor : ∀ x → compare (store x) anchor ≡ relative x
    factor x = funExt (ok x anchor)

    only-complement : ∀ x y → store x ≡ store y → (x ≡ y) ⊎ (y ≡ complement x)
    only-complement x y p = cases (y anchor ⊕ x anchor) x y (funExt λ i →
      sym (⊕-invol (y anchor) (y i))
      ∙ cong (y anchor ⊕_) (sym (same x y p anchor i))
      ∙ ⊕-assoc (y anchor) (x anchor) (x i))

    -- Resetting a peer is stronger than forgetting one. The local reset
    -- must implement a real change that preserves i and sets j to known.
    module Reset (i j : I) (known : Bool)
                 (reset : View → View) (change : Bits → Bits)
                 (realizes : ∀ x → reset (store x) ≡ store (change x))
                 (keep : ∀ x → change x i ≡ x i)
                 (set : ∀ x → change x j ≡ known) where

      read : View → Bool
      read v = known ⊕ compare (reset v) j i

      correct : ∀ x → read (store x) ≡ x i
      correct x = cong (known ⊕_)
        (cong (λ v → compare v j i) (realizes x)
         ∙ ok (change x) j i ∙ cong₂ _⊕_ (set x) (keep x))
        ∙ ⊕-invol known (x i)

-- Vary only i,j. A third peer with fixed bit a survives the departure
-- of j. Every claim below includes a. Other unchanged controls are implicit.
-- A global complement changes a and lies outside this four-point slice.
module Drop (View : Type₀) (store : Bool × Bool → View) (a : Bool)
            (full : View → Bool → Bool × Bool → Bool)
            (after : View → Bool → Bool → Bool)
            (accept : ∀ i j → full (store (i , j)) a (i , j) ≡ true)
            (reject : ∀ i j → (full (store (i , j)) a (not i , j) ≡ false) ×
                              (full (store (i , j)) a (i , not j) ≡ false))
            (keep : ∀ i j → after (store (i , j)) a i ≡ true)
            (refuse : ∀ i j → after (store (i , j)) a (not i) ≡ false) where

  private
    agree : ∀ b c (test : Bool → Bool) → test (not b) ≡ false → test c ≡ true → b ≡ c
    agree false false _ _ _ = refl
    agree true true _ _ _ = refl
    agree false true _ p q = ⊥.rec (false≢true (sym p ∙ q))
    agree true false _ p q = ⊥.rec (false≢true (sym p ∙ q))

  -- The later test uses the very same receipt. It separates the diagonals
  -- as well as flips of i, so the full test need only catch flips of j.
  injective : ∀ x y → store x ≡ store y → x ≡ y
  injective (i , j) (k , l) p t = same-i t , same-j t
    where
    same-i : i ≡ k
    same-i = agree i k (after (store (i , j)) a) (refuse i j)
      (cong (λ v → after v a k) p ∙ keep k l)
    same-j : j ≡ l
    same-j = agree j l (λ b → full (store (i , j)) a (i , b)) (snd (reject i j))
      (cong₂ (λ v b → full v a (b , l)) p same-i ∙ accept k l)

  -- In particular, a Boolean receipt would give a contradiction by taking
  -- both maps to be the identity.
  no-one-bit : (encode : View → Bool) (decode : Bool → View) →
               (∀ x → decode (encode (store x)) ≡ store x) → ⊥
  no-one-bit encode decode ok = false≢true
    (cong fst (unique (false , true) (true , false) (p ∙ sym q)))
    where
    code : Bool × Bool → Bool
    code x = encode (store x)
    unique : ∀ x y → code x ≡ code y → x ≡ y
    unique x y r = injective x y (sym (ok x) ∙ cong decode r ∙ ok y)
    other : ∀ b c → (b ≡ c → ⊥) → c ≡ not b
    other false false f = ⊥.rec (f refl)
    other false true _ = refl
    other true false _ = refl
    other true true f = ⊥.rec (f refl)
    p : code (false , true) ≡ not (code (false , false))
    p = other _ _ λ r → false≢true (cong snd (unique (false , false) (false , true) r))
    q : code (true , false) ≡ not (code (false , false))
    q = other _ _ λ r → false≢true (cong fst (unique (false , false) (true , false) r))

-- One sensitive column of an arbitrary pair observable suffices. The
-- anchor value b is fixed on the slice, never supplied to the local test.
module Sensitive (I : Type₀) (a : I) (A : Type₀) (t : Bool → Bool → A)
                 (b : Bool) (separates : t false b ≡ t true b → ⊥)
                 (View : Type₀) (store : (I → Bool) → View)
                 (test : View → (i : I) → (i ≡ a → ⊥) → A)
                 (ok : ∀ x i apart → test (store x) i apart ≡ t (x i) (x a)) where
  private
    -- A disagreement of bits proves that i differs from the anchor.
    -- No decision procedure for equality of indices or outputs is needed.
    agree : ∀ u v → ((u ≡ v → ⊥) → t u b ≡ t v b) → u ≡ v
    agree false false _ = refl
    agree true true _ = refl
    agree false true f = ⊥.rec (separates (f false≢true))
    agree true false f = ⊥.rec (separates (sym (f (λ p → false≢true (sym p)))))

  injective : ∀ x y → x a ≡ b → y a ≡ b → store x ≡ store y → x ≡ y
  injective x y xa ya p = funExt point
    where
    point : ∀ i → x i ≡ y i
    point i = agree (x i) (y i) λ differ →
      let apart : i ≡ a → ⊥
          apart q = differ (cong x q ∙ xa ∙ sym ya ∙ sym (cong y q))
      in sym (ok x i apart ∙ cong (t (x i)) xa)
         ∙ cong (λ v → test v i apart) p
         ∙ ok y i apart ∙ cong (t (y i)) ya
