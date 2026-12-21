{-# OPTIONS --safe --without-K #-}

-- One message before the query. No knowledge of the sender at the receiver
-- except this message and a fixed shared evaluator.
module RecordGeometry.Delegation where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Nat using (Nat; zero; suc)

data Empty : Set where

sym : ∀ {X : Set} {a b : X} → a ≡ b → b ≡ a
sym refl = refl

chain : ∀ {X : Set} {a b c : X} → a ≡ b → b ≡ c → a ≡ c
chain refl bc = bc

cong : ∀ {X Y : Set} (f : X → Y) {a b} → a ≡ b → f a ≡ f b
cong f refl = refl

record Service {H Q R : Set} (task : H → Q → R) (M : Set) : Set where
  constructor protocol
  field
    send : H → M
    apply : M → Q → R
    exact : ∀ h q → apply (send h) q ≡ task h q

-- Any protocol induces a factorization of required future behavior.
module Fibres {H Q R M : Set} {task : H → Q → R} (s : Service task M) where
  open Service s

  same : ∀ {h k} → send h ≡ send k → ∀ q → task h q ≡ task k q
  same {h} {k} e q = chain (sym (exact h q))
    (chain (cong (λ m → apply m q) e) (exact k q))

data Bits : Nat → Set where
  nil : Bits zero
  _::_ : ∀ {n} → Bool → Bits n → Bits (suc n)
infixr 5 _::_

xor : Bool → Bool → Bool
xor false b = b
xor true false = true
xor true true = false

mix : ∀ {n} → Bits n → Bits n → Bits n
mix nil nil = nil
mix (x :: xs) (y :: ys) = xor x y :: mix xs ys

zeros : ∀ n → Bits n
zeros zero = nil
zeros (suc n) = false :: zeros n

dot : ∀ {n} → Bits n → Bits n → Bool
dot nil nil = false
dot (x :: xs) (false :: qs) = dot xs qs
dot (x :: xs) (true :: qs) = xor x (dot xs qs)

off : ∀ {n} (x : Bits n) → dot x (zeros n) ≡ false
off nil = refl
off (x :: xs) = off xs

first : ∀ {n} x (xs : Bits n) → dot (x :: xs) (true :: zeros n) ≡ x
first false xs rewrite off xs = refl
first true xs rewrite off xs = refl

-- Testing one coordinate and recurring on the tail separates all masks.
separate : ∀ {n} (x y : Bits n) → (∀ q → dot x q ≡ dot y q) → x ≡ y
separate nil nil agree = refl
separate {suc n} (x :: xs) (y :: ys) agree
  with chain (sym (first x xs)) (chain (agree (true :: zeros n)) (first y ys))
... | refl = cong (λ t → x :: t) (separate xs ys (λ q → agree (false :: q)))

record Pair (n : Nat) : Set where
  constructor pair
  field left right : Bits n

mask : ∀ {n} → Pair n → Bits n
mask (pair x y) = mix x y

future : ∀ {n} → Pair n → Bits n → Bool
future h = dot (mask h)

compact : ∀ n → Service (future {n}) (Bits n)
compact n = protocol mask dot (λ h q → refl)

necessary : ∀ {n M} (s : Service (future {n}) M) (h k : Pair n) →
  Service.send s h ≡ Service.send s k → mask h ≡ mask k
necessary s h k e = separate (mask h) (mask k) (Fibres.same s e)

onto : ∀ {n} (x : Bits n) → mask (pair (zeros n) x) ≡ x
onto nil = refl
onto (x :: xs) = cong (λ t → x :: t) (onto xs)

-- Even a completely different message format contains an embedded copy
-- of the mask set. The bound on bit lengths uses finite cardinalities.
embedding : ∀ {n M} (s : Service (future {n}) M) (x y : Bits n) →
  Service.send s (pair (zeros n) x) ≡ Service.send s (pair (zeros n) y) → x ≡ y
embedding {n} s x y e = chain (sym (onto x))
  (chain (necessary s (pair (zeros n) x) (pair (zeros n) y) e) (onto y))

-- A raw (n+1)-bit language. The leading bit permits dependence on a
-- presentation tag. Its value alone decides legality before any query.
run : ∀ {n} → Bits (suc n) → Bits n → Bool → Bool
run (false :: m) q tag = dot m q
run (true :: m) q tag = xor tag (dot m q)

accept : ∀ {n} → Bits (suc n) → Bool
accept (b :: m) = xor true b

Stable : ∀ {n} → Bits (suc n) → Set
Stable {n} c = ∀ (q : Bits n) → run c q false ≡ run c q true

sound : ∀ {n} (c : Bits (suc n)) → accept c ≡ true → Stable c
sound (false :: m) ok q = refl
sound (true :: m) ()

complete : ∀ {n} (c : Bits (suc n)) → Stable c → accept c ≡ true
complete (false :: m) stable = refl
complete {n} (true :: m) stable with stable (zeros n)
... | e rewrite off m = e

erase : ∀ {n} → Bits n → Bits (suc n)
erase m = false :: m

represented : ∀ {n} (m : Bits n) q tag → run (erase m) q tag ≡ dot m q
represented m q tag = refl

-- Complete deterministic inspection of an unrestricted table.
-- Identical answers on the actual adaptive path imply identical verdicts.
module Audit (Cell : Set) where
  data Test : Set where
    stop : Bool → Test
    ask : Cell → (Bool → Test) → Test

  verdict : Test → (Cell → Bool) → Bool
  verdict (stop b) f = b
  verdict (ask i k) f = verdict (k (f i)) f

  data Both (A B : Set) : Set where
    both : A → B → Both A B

  PathAgrees : Test → (Cell → Bool) → (Cell → Bool) → Set
  PathAgrees (stop b) f g = true ≡ true
  PathAgrees (ask i k) f g = Both (f i ≡ g i) (PathAgrees (k (f i)) f g)

  -- If an invalid table agrees on the accepting path, soundness fails.
  same-verdict : ∀ t f g → PathAgrees t f g → verdict t f ≡ verdict t g
  same-verdict (stop b) f g p = refl
  same-verdict (ask i k) f g (both e rest) = chain
    (same-verdict (k (f i)) f g rest) (cong (λ b → verdict (k b) g) e)

