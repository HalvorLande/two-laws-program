{-# OPTIONS --safe --without-K #-}

module Wall1.SpecializeCode where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import LawV2.SelfContainmentGenerativity using
  (Fin; fsuc; fzero; _⊎_; inl; inr; cong; trans; sym; Injective; fin-inj-le; _≤_)
open import LawV2.WeakeningMarginalProvenance using
  (fin-sum-from; fin-sum-to; fin-sum-from-to; fin-sum-to-from)
import Wall1.SpecializeMotive as M

data Profile : Set where direct wrapped : Profile
data Digit : Profile → Set where
  raw : Digit direct
  move hold : ∀ {r} → Digit r

private variable
  r : Profile
  n k : Nat

mode : Digit r → M.Mode
mode raw = M.bare
mode move = M.moving
mode hold = M.frozen

inject : {x y : Digit r} → mode x ≡ mode y → x ≡ y
inject {x = raw} {raw} _ = refl
inject {x = move} {move} _ = refl
inject {x = hold} {hold} _ = refl

data Word (r : Profile) : Nat → Set where
  [] : Word r zero
  _∷_ : Digit r → Word r n → Word r (suc n)

size : Profile → Nat → Nat
size r zero = 1
size wrapped (suc n) = size wrapped n + size wrapped n
size direct (suc n) = size direct n + (size direct n + size direct n)

encode : Word r n → Fin (size r n)
encode [] = fzero
encode {wrapped} {suc n} (move ∷ w) = fin-sum-to {size wrapped n} {size wrapped n} (inl (encode w))
encode {wrapped} {suc n} (hold ∷ w) = fin-sum-to {size wrapped n} {size wrapped n} (inr (encode w))
encode {direct} {suc n} (raw ∷ w) = fin-sum-to {size direct n} {size direct n + size direct n} (inl (encode w))
encode {direct} {suc n} (move ∷ w) = fin-sum-to {size direct n} {size direct n + size direct n} (inr (fin-sum-to {size direct n} {size direct n} (inl (encode w))))
encode {direct} {suc n} (hold ∷ w) = fin-sum-to {size direct n} {size direct n + size direct n} (inr (fin-sum-to {size direct n} {size direct n} (inr (encode w))))

decode : (r : Profile) (n : Nat) → Fin (size r n) → Word r n
decode r zero _ = []
decode wrapped (suc n) i with fin-sum-from {size wrapped n} {size wrapped n} i
... | inl j = move ∷ decode wrapped n j
... | inr j = hold ∷ decode wrapped n j
decode direct (suc n) i with fin-sum-from {size direct n} {size direct n + size direct n} i
... | inl j = raw ∷ decode direct n j
... | inr j with fin-sum-from {size direct n} {size direct n} j
...   | inl k = move ∷ decode direct n k
...   | inr k = hold ∷ decode direct n k

round : (w : Word r n) → decode r n (encode w) ≡ w
round [] = refl
round {wrapped} {suc n} (move ∷ w) rewrite fin-sum-from-to {size wrapped n} {size wrapped n} (inl (encode w)) | round w = refl
round {wrapped} {suc n} (hold ∷ w) rewrite fin-sum-from-to {size wrapped n} {size wrapped n} (inr (encode w)) | round w = refl
round {direct} {suc n} (raw ∷ w) rewrite fin-sum-from-to {size direct n} {size direct n + size direct n} (inl (encode w)) | round w = refl
round {direct} {suc n} (move ∷ w) rewrite fin-sum-from-to {size direct n} {size direct n + size direct n} (inr (fin-sum-to {size direct n} {size direct n} (inl (encode w))))
                                    | fin-sum-from-to {size direct n} {size direct n} (inl (encode w)) | round w = refl
round {direct} {suc n} (hold ∷ w) rewrite fin-sum-from-to {size direct n} {size direct n + size direct n} (inr (fin-sum-to {size direct n} {size direct n} (inr (encode w))))
                                    | fin-sum-from-to {size direct n} {size direct n} (inr (encode w)) | round w = refl

back : ∀ r n i → encode (decode r n i) ≡ i
back r zero fzero = refl
back wrapped (suc n) i with fin-sum-from {size wrapped n} {size wrapped n} i
                           | fin-sum-to-from {size wrapped n} {size wrapped n} i
... | inl j | e rewrite back wrapped n j = e
... | inr j | e rewrite back wrapped n j = e
back direct (suc n) i with fin-sum-from {size direct n} {size direct n + size direct n} i
                          | fin-sum-to-from {size direct n} {size direct n + size direct n} i
... | inl j | e rewrite back direct n j = e
... | inr j | e with fin-sum-from {size direct n} {size direct n} j
                   | fin-sum-to-from {size direct n} {size direct n} j
...   | inl k | f rewrite back direct n k | f = e
...   | inr k | f rewrite back direct n k | f = e

lower : (send : Word r n → Fin k) → Injective send → size r n ≤ k
lower {r} {n} send h = fin-inj-le (λ i → send (decode r n i)) inject′
  where
  inject′ : Injective (λ i → send (decode r n i))
  inject′ {i} {j} eq = trans (sym (back r n i)) (trans (cong encode (h eq)) (back r n j))
