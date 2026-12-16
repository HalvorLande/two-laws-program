{-# OPTIONS --safe --without-K #-}

module Wall1.GenericCost where

-- One fixed ground argument is enough for an unbounded loss.
-- The reader receives the query index and an independently chosen
-- finite message, not the hidden family or its point instance.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import LawV2.GenericSubstitutionNaturality using (cong; cong₂; trans; sym)
open import LawV2.SelfContainmentGenerativity using
  (Fin; _≤_; z≤n; s≤s; ≤-refl; ≤-trans)
open import Wall1.SpecializeCode using
  (Digit; Word; wrapped; move; hold; []; _∷_; size; encode; decode; round; lower)
open import Wall1.ForkTree using (Tree; hole; point; fork; _[_])
open import Wall1.ForkSyntax using (Live; root; left; right)
open import Wall1.ForkKernels using (classify; open-path; ground)
open import Wall1.GenericImage using (fixed)
open import Wall1.GenericHidden using (input; double; at-double)
open import Wall1.ConsumerSyntax using (Empty)

private variable
  n k : Nat
  a b x y : Tree

private
  fst₁ : fork a b ≡ fork x y → a ≡ x
  fst₁ refl = refl

  snd₂ : fork a b ≡ fork x y → b ≡ y
  snd₂ refl = refl

  constant : ∀ t x → ((t [ double ]) [ x ]) ≡ (t [ double ])
  constant hole _ = refl
  constant point _ = refl
  constant (fork a b) x = cong₂ fork (constant a x) (constant b x)

  rank : Tree → Nat
  rank point = zero
  rank hole = zero
  rank (fork a b) = suc (rank a + rank b)

  more : n ≤ k → n ≤ suc k
  more z≤n = z≤n
  more (s≤s h) = s≤s (more h)

  first : ∀ n k → n ≤ n + k
  first zero _ = z≤n
  first (suc n) k = s≤s (first n k)

  second : ∀ n k → k ≤ n + k
  second zero _ = ≤-refl
  second (suc n) k = more (second n k)

  fit : Live a → ∀ x → rank x ≤ rank (a [ x ])
  fit root _ = ≤-refl
  fit (left {t = a} {s = b} d) x =
    more (≤-trans (fit d x) (first (rank (a [ x ])) (rank (b [ x ]))))
  fit (right {s = b} {t = a} d) x =
    more (≤-trans (fit d x) (second (rank (a [ x ])) (rank (b [ x ]))))

  impossible : ∀ {A : Set} → Empty → A
  impossible ()

  short : suc n ≤ n → Empty
  short (s≤s h) = short h

  bigger : rank x ≤ n → rank x ≡ suc n → Empty
  bigger p h = short (cast h p)
    where
    cast : ∀ {i j} → i ≡ suc j → i ≤ j → suc j ≤ j
    cast refl q = q

  proper : Live (fork a b) → ∀ x → ((fork a b) [ x ]) ≡ x → Empty
  proper {a} {b} (left d) x e = bigger {x = x}
    (≤-trans (fit d x) (first (rank (a [ x ])) (rank (b [ x ])))) (sym (cong rank e))
  proper {a} {b} (right d) x e = bigger {x = x}
    (≤-trans (fit d x) (second (rank (a [ x ])) (rank (b [ x ])))) (sym (cong rank e))

module Bound (t s : Tree) (pin : (t [ point ]) ≡ (s [ point ])) (neq : t ≡ s → Empty) where
  T = t [ double ]
  D = s [ double ]

  separate : T ≡ D → Empty
  separate e = neq (at-double {t} {s} pin e)

  Bit = Digit wrapped
  Bits = Word wrapped

  leaf : Bit → Tree
  leaf move = hole
  leaf hold = T

  comb : Bits n → Tree → Tree
  comb [] z = z
  comb (d ∷ w) z = fork (leaf d) (comb w z)

  family : Bits n → Tree
  family w = comb w hole

  live : (w : Bits n) → Live (family w)
  live [] = root
  live (d ∷ w) = right (live w)

  common : Nat → Tree
  common zero = T
  common (suc n) = fork T (common n)

  tie : (d : Bit) → ((leaf d) [ T ]) ≡ T
  tie move = refl
  tie hold = constant t T

  common-input : (w : Bits n) → input t (family w) double ≡ common n
  common-input [] = refl
  common-input (d ∷ w) = cong₂ fork (tie d) (common-input w)

  private
    distinguish : (i j : Bit) → ((leaf i) [ D ]) ≡ ((leaf j) [ D ]) → i ≡ j
    distinguish move move _ = refl
    distinguish hold hold _ = refl
    distinguish hold move e with separate (trans (sym (constant t D)) e)
    ... | ()
    distinguish move hold e with separate (sym (trans e (constant t D)))
    ... | ()

  recover : (v w : Bits n) {a b : Tree} →
            ((comb v a) [ D ]) ≡ ((comb w b) [ D ]) → v ≡ w
  recover [] [] _ = refl
  recover (i ∷ v) (j ∷ w) e =
    cong₂ _∷_ (distinguish i j (fst₁ e)) (recover v w (snd₂ e))

  minimal : (send : Bits n → Fin k) →
            (∀ v w → input t (family v) double ≡ input t (family w) double →
                     send v ≡ send w → input s (family v) double ≡ input s (family w) double) →
            size wrapped n ≤ k
  minimal send h = lower send λ { {v} {w} e →
    recover v w {hole} {hole} (h v w (trans (common-input v) (sym (common-input w))) e) }

  issue : (n : Nat) → Fin (size wrapped n) → Tree
  issue n i = input s (family (decode wrapped n i)) double

  exact : (w : Bits n) → issue n (encode w) ≡ input s (family w) double
  exact w = cong (λ z → input s (family z) double) (round w)

  -- In the full fibre the final copy may be literal too. Store that
  -- digit first, followed by the n left-hand choices. This includes
  -- the one entirely ground history. The argument is still fixed.
  whole : Bits (suc n) → Tree
  whole (d ∷ w) = comb w (leaf d)

  appears : (w : Bits (suc n)) → input t (whole w) double ≡ common n
  appears (d ∷ []) = tie d
  appears (d ∷ (i ∷ w)) = cong₂ fork (tie i) (appears (d ∷ w))

  private
    block : (g : Tree) → (g [ T ]) ≡ T → Σ Bit λ d → g ≡ leaf d
    block hole _ = move , refl
    block point e = hold , e
    block (fork a b) e with classify (fork a b)
    ... | open-path d = impossible (proper d T e)
    ... | ground h = hold , trans (sym (fixed h T)) e

  cover : ∀ n g → input t g double ≡ common n →
          Σ (Bits (suc n)) λ w → g ≡ whole w
  cover zero g e with block g e
  ... | i , h = (i ∷ []) , h
  cover (suc n) point ()
  cover (suc n) hole e = impossible (bigger {x = T}
    (first (rank T) (rank (common n))) (cong rank e))
  cover (suc n) (fork a b) e with block a (fst₁ e) | cover n b (snd₂ e)
  ... | i , h | (d ∷ w) , k = (d ∷ (i ∷ w)) , cong₂ fork h k

  faithful : (v w : Bits (suc n)) →
             input s (whole v) double ≡ input s (whole w) double → v ≡ w
  faithful (i ∷ []) (j ∷ []) e = cong (λ d → d ∷ []) (distinguish i j e)
  faithful (i ∷ (x ∷ v)) (j ∷ (y ∷ w)) e with faithful (i ∷ v) (j ∷ w) (snd₂ e)
  ... | refl = cong (λ d → i ∷ (d ∷ v)) (distinguish x y (fst₁ e))

  full-minimum : (send : Bits (suc n) → Fin k) →
    (∀ v w → send v ≡ send w → input s (whole v) double ≡ input s (whole w) double) →
    size wrapped (suc n) ≤ k
  full-minimum send h = lower send λ { {v} {w} e → faithful v w (h v w e) }

  full-exact : (w : Bits (suc n)) →
    input s (whole (decode wrapped (suc n) (encode w))) double ≡ input s (whole w) double
  full-exact w = cong (λ z → input s (whole z) double) (round w)
