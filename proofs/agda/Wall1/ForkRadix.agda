{-# OPTIONS --safe --without-K #-}

module Wall1.ForkRadix where

open import Agda.Builtin.Nat using (Nat; _+_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import LawV2.SelfContainmentGenerativity using
  (Fin; fzero; inl; inr; cong; trans; sym; Injective; fin-inj-le; _≤_)
open import LawV2.WeakeningMarginalProvenance using
  (fin-sum-from; fin-sum-to; fin-sum-from-to; fin-sum-to-from)

data Base : Set where
  one two three : Base

data Tag : Base → Set where
  only : Tag one
  lo hi : Tag two
  first second third : Tag three

infixr 5 _∷ʳ_
data Record : List Base → Set where
  end : Record []
  _∷ʳ_ : ∀ {b bs} → Tag b → Record bs → Record (b ∷ bs)

count : List Base → Nat
count [] = 1
count (one ∷ bs) = count bs
count (two ∷ bs) = count bs + count bs
count (three ∷ bs) = count bs + (count bs + count bs)

-- The head selects a block, and the suffix selects a position in that block.
pack : ∀ {bs} → Record bs → Fin (count bs)
pack end = fzero
pack (only ∷ʳ w) = pack w
pack {two ∷ bs} (lo ∷ʳ w) = fin-sum-to {count bs} {count bs} (inl (pack w))
pack {two ∷ bs} (hi ∷ʳ w) = fin-sum-to {count bs} {count bs} (inr (pack w))
pack {three ∷ bs} (first ∷ʳ w) =
  fin-sum-to {count bs} {count bs + count bs} (inl (pack w))
pack {three ∷ bs} (second ∷ʳ w) =
  fin-sum-to {count bs} {count bs + count bs}
    (inr (fin-sum-to {count bs} {count bs} (inl (pack w))))
pack {three ∷ bs} (third ∷ʳ w) =
  fin-sum-to {count bs} {count bs + count bs}
    (inr (fin-sum-to {count bs} {count bs} (inr (pack w))))

unpack : (bs : List Base) → Fin (count bs) → Record bs
unpack [] _ = end
unpack (one ∷ bs) i = only ∷ʳ unpack bs i
unpack (two ∷ bs) i with fin-sum-from {count bs} {count bs} i
... | inl j = lo ∷ʳ unpack bs j
... | inr j = hi ∷ʳ unpack bs j
unpack (three ∷ bs) i with fin-sum-from {count bs} {count bs + count bs} i
... | inl j = first ∷ʳ unpack bs j
... | inr j with fin-sum-from {count bs} {count bs} j
...   | inl k = second ∷ʳ unpack bs k
...   | inr k = third ∷ʳ unpack bs k

roundtrip : ∀ {bs} (w : Record bs) → unpack bs (pack w) ≡ w
roundtrip end = refl
roundtrip (only ∷ʳ w) rewrite roundtrip w = refl
roundtrip {two ∷ bs} (lo ∷ʳ w)
  rewrite fin-sum-from-to {count bs} {count bs} (inl (pack w)) | roundtrip w = refl
roundtrip {two ∷ bs} (hi ∷ʳ w)
  rewrite fin-sum-from-to {count bs} {count bs} (inr (pack w)) | roundtrip w = refl
roundtrip {three ∷ bs} (first ∷ʳ w)
  rewrite fin-sum-from-to {count bs} {count bs + count bs} (inl (pack w))
        | roundtrip w = refl
roundtrip {three ∷ bs} (second ∷ʳ w)
  rewrite fin-sum-from-to {count bs} {count bs + count bs}
            (inr (fin-sum-to {count bs} {count bs} (inl (pack w))))
        | fin-sum-from-to {count bs} {count bs} (inl (pack w)) | roundtrip w = refl
roundtrip {three ∷ bs} (third ∷ʳ w)
  rewrite fin-sum-from-to {count bs} {count bs + count bs}
            (inr (fin-sum-to {count bs} {count bs} (inr (pack w))))
        | fin-sum-from-to {count bs} {count bs} (inr (pack w)) | roundtrip w = refl

back : ∀ bs i → pack (unpack bs i) ≡ i
back [] fzero = refl
back (one ∷ bs) i = back bs i
back (two ∷ bs) i with fin-sum-from {count bs} {count bs} i
                     | fin-sum-to-from {count bs} {count bs} i
... | inl j | e rewrite back bs j = e
... | inr j | e rewrite back bs j = e
back (three ∷ bs) i with fin-sum-from {count bs} {count bs + count bs} i
                       | fin-sum-to-from {count bs} {count bs + count bs} i
... | inl j | e rewrite back bs j = e
... | inr j | e with fin-sum-from {count bs} {count bs} j
                   | fin-sum-to-from {count bs} {count bs} j
...   | inl k | f rewrite back bs k | f = e
...   | inr k | f rewrite back bs k | f = e

lower-bound : ∀ {k} (bs : List Base) (send : Record bs → Fin k) →
              Injective send → count bs ≤ k
lower-bound bs send h = fin-inj-le (λ i → send (unpack bs i)) inj
  where
  inj : Injective (λ i → send (unpack bs i))
  inj {i} {j} eq = trans (sym (back bs i)) (trans (cong pack (h eq)) (back bs j))
