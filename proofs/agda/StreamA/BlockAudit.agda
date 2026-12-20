{-# OPTIONS --safe --without-K #-}
module StreamA.BlockAudit where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.Equality using (_≡_; refl)

-- Measure payout in units of the per-tick stake. A held tick returns
-- one unit. An active tick returns zero or two. The gate is declared
-- before the fresh bit but future gates can differ on the two subtrees.
data Tree : Nat → Set where
  end : Tree 0
  fork : ∀ {n} → Bool → Tree n → Tree n → Tree (suc n)

pay : Bool → Bool → Nat
pay false _ = 1
pay true false = 0
pay true true = 2

-- Compressed summary. u active wins, v active losses, h holds.
record Summary : Set where
  constructor counts
  field wins losses holds : Nat

push : Bool → Bool → Summary → Summary
push false _ (counts u v h) = counts u v (suc h)
push true false (counts u v h) = counts u (suc v) h
push true true (counts u v h) = counts (suc u) v h

receipt : Summary → Nat
receipt (counts u v h) = h + (u + u)

carry : ∀ a b → a + suc b ≡ suc (a + b)
carry zero b = refl
carry (suc a) b rewrite carry a b = refl

summary-step : ∀ a b x → receipt (push a b x) ≡ pay a b + receipt x
summary-step false b (counts u v h) = refl
summary-step true false (counts u v h) = refl
summary-step true true (counts u v h)
  rewrite carry u u | carry h (suc (u + u)) | carry h (u + u) = refl

-- Total payout over all continuations, with r units already received.
total : ∀ {n} → Tree n → Nat → Nat
total end r = r
total (fork a left right) r =
  total left (pay a false + r) + total right (pay a true + r)

twice : Nat → Nat
twice n = n + n

copies : Nat → Nat → Nat
copies zero x = x
copies (suc n) x = twice (copies n x)

assoc : ∀ a b c → (a + b) + c ≡ a + (b + c)
assoc zero b c = refl
assoc (suc a) b c rewrite assoc a b c = refl

drop : ∀ n → n + 0 ≡ n
drop zero = refl
drop (suc n) rewrite drop n = refl

swap : ∀ a b → a + b ≡ b + a
swap zero b rewrite drop b = refl
swap (suc a) b rewrite carry b a | swap a b = refl

sym-assoc : ∀ x y z → x + (y + z) ≡ (x + y) + z
sym-assoc zero y z = refl
sym-assoc (suc x) y z rewrite assoc x y z = refl

exchange : ∀ a b c → a + (b + c) ≡ b + (a + c)
exchange a b c rewrite sym-assoc a b c | swap a b | assoc b a c = refl

distrib : ∀ n a b → copies n a + copies n b ≡ copies n (a + b)
distrib zero a b = refl
distrib (suc n) a b
  rewrite assoc (copies n a) (copies n a) (twice (copies n b))
        | exchange (copies n a) (copies n b) (copies n b)
        | sym-assoc (copies n a) (copies n b) (copies n a + copies n b)
        | distrib n a b = refl

mid : ∀ n r a → (n + (pay a false + r)) + (n + (pay a true + r))
                 ≡ twice (suc n + r)
mid n r false rewrite carry n r = refl
mid n r true rewrite carry n (suc r) | carry n r | carry (n + r) (suc (n + r)) = refl

-- 2^n copies of r+n. No independence of the successive gates is needed.
fair : ∀ {n} (t : Tree n) r → total t r ≡ copies n (n + r)
fair end r = refl
fair (fork {n} a left right) r
  rewrite fair left (pay a false + r) | fair right (pay a true + r)
        | distrib n (n + (pay a false + r)) (n + (pay a true + r))
        | mid n r a = twice-copies n (suc n + r)
  where
  twice-copies : ∀ k x → copies k (twice x) ≡ twice (copies k x)
  twice-copies zero x = refl
  twice-copies (suc k) x rewrite twice-copies k x = refl
