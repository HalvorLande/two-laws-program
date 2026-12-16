{-# OPTIONS --safe --without-K #-}

module Wall1.StructuralSeeds where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero)
open import LawV2.SelfContainmentGenerativity using (¬_; Fin; fzero; cong; sym; trans)
open import Wall1.TwoPins using (flip)
open import Wall1.OrbitControl using (Env; lookup)
open import Wall1.ContextualSeeds using (Seed; end; ask; result; _≈_; module Constant)

-- Two arguments and the endpoints star, z. Closed here means no
-- remaining selector premises. The neutral z is still available.
-- No Unit eliminator, object lambda or test on an argument is allowed.
data Op : Set where
  first second : Op
  emit : Bool → Op

pick : ∀ {A : Set} → (Bool → A) → Op → A → A → A
pick k first a b = a
pick k second a b = b
pick k (emit c) a b = k c

data Body (n : Nat) : Set where
  bare : Op → Body n
  call : Fin n → Body n → Body n → Body n

Assignment : Nat → Set
Assignment n = Fin n → Op

empty : Assignment zero
empty ()

resolve : ∀ {n} → Assignment n → Body n → Op
resolve ρ (bare a) = a
resolve ρ (call i u v) = pick emit (ρ i) (resolve ρ u) (resolve ρ v)

four : ∀ t → t ≡ bare (resolve empty t)
four (bare c) = refl
four (call () u v)

apply : ∀ {n} → Body n → Seed n → Seed n → Seed n
apply (bare c) p q = pick end c p q
apply (call i u v) p q = ask i (apply u p q) (apply v p q)

-- In a simultaneous substitution the image of z and all selector
-- bodies live in the target. Occurrences of a selector share one body.
record Sub (m n : Nat) : Set where
  constructor images
  field
    neutral : Seed n
    body : Fin m → Body n
open Sub

sub : ∀ {m n} → Sub m n → Seed m → Seed n
sub σ (end false) = end false
sub σ (end true) = neutral σ
sub σ (ask i p q) = apply (body σ i) (sub σ p) (sub σ q)

-- Read in a context in which the source z may already have been
-- replaced. Selector constants refer to the target endpoints.
private
  mark : Bool → Bool → Bool
  mark a false = false
  mark a true = a

  bit : Op → Bool → Bool → Bool
  bit = pick (λ b → b)

  run : ∀ {n} → Bool → Assignment n → Seed n → Bool
  run a ρ (end b) = mark a b
  run a ρ (ask i p q) = bit (ρ i) (run a ρ p) (run a ρ q)

read : ∀ {n} → Assignment n → Seed n → Bool
read = run true

read-end : ∀ {n} (ρ : Assignment n) b → read ρ (end b) ≡ b
read-end ρ false = refl
read-end ρ true = refl

read-ask : ∀ {n} (ρ : Assignment n) i p q →
           read ρ (ask i p q) ≡ pick (λ b → b) (ρ i) (read ρ p) (read ρ q)
read-ask ρ i p q = refl

private
  apply-law : ∀ {n} (ρ : Assignment n) t p q →
              read ρ (apply t p q) ≡ bit (resolve ρ t) (read ρ p) (read ρ q)
  apply-law ρ (bare first) p q = refl
  apply-law ρ (bare second) p q = refl
  apply-law ρ (bare (emit false)) p q = refl
  apply-law ρ (bare (emit true)) p q = refl
  apply-law ρ (call i l r) p q with ρ i
  ... | first = apply-law ρ l p q
  ... | second = apply-law ρ r p q
  ... | emit c = refl

pull : ∀ {m n} → Sub m n → Assignment n → Assignment m
pull σ ρ i = resolve ρ (body σ i)

specialize : ∀ {m n} (σ : Sub m n) ρ t →
             read ρ (sub σ t) ≡ run (read ρ (neutral σ)) (pull σ ρ) t
specialize σ ρ (end false) = refl
specialize σ ρ (end true) = refl
specialize σ ρ (ask i p q)
  rewrite apply-law ρ (body σ i) (sub σ p) (sub σ q)
        | specialize σ ρ p | specialize σ ρ q = refl

specialize-z : ∀ {m n} (f : Fin m → Body n) ρ t →
               read ρ (sub (images (end true) f) t) ≡ read (λ i → resolve ρ (f i)) t
specialize-z f ρ t = specialize (images (end true) f) ρ t

-- A test for every simultaneous choice of the four operations. This
-- asserts no surjectivity onto all Boolean functions of the choices.
infix 4 _∼_
_∼_ : ∀ {n} → Seed n → Seed n → Set
p ∼ q = ∀ ρ → read ρ p ≡ read ρ q

reflects : ∀ {b c} → end {zero} b ∼ end c → b ≡ c
reflects {b} {c} h = trans (sym (read-end empty b)) (trans (h empty) (read-end empty c))

-- To tell whether a reading came from a leaf or a selector constant,
-- reverse just the constants in the assignment. A reading from a leaf
-- survives unchanged. A reading from a constant reverses. Thus two
-- open tests also determine the result after z is replaced by star.
private
  invert : Op → Op
  invert first = first
  invert second = second
  invert (emit b) = emit (flip b)

  invert-all : ∀ {n} → Assignment n → Assignment n
  invert-all ρ i = invert (ρ i)

  merge : Bool → Bool → Bool → Bool
  merge true u v = u
  merge false false v = false
  merge false true v = flip v

  recover : ∀ {n} a (ρ : Assignment n) t →
            run a ρ t ≡ merge a (read ρ t) (read (invert-all ρ) t)
  recover true ρ t = refl
  recover false ρ (end false) = refl
  recover false ρ (end true) = refl
  recover false ρ (ask i p q) with ρ i
  ... | first = recover false ρ p
  ... | second = recover false ρ q
  ... | emit false = refl
  ... | emit true = refl

  change : ∀ {n} (p q : Seed n) → p ∼ q → ∀ a ρ → run a ρ p ≡ run a ρ q
  change p q h a ρ rewrite recover a ρ p | recover a ρ q
                         | h ρ | h (invert-all ρ) = refl

stable : ∀ {m n} (σ : Sub m n) (p q : Seed m) → p ∼ q → sub σ p ∼ sub σ q
stable σ p q h ρ = trans (specialize σ ρ p)
  (trans (change p q h (read ρ (neutral σ)) (pull σ ρ)) (sym (specialize σ ρ q)))

under : ∀ {n} i (p q r s : Seed n) → p ∼ q → r ∼ s → ask i p r ∼ ask i q s
under i p q r s h k ρ rewrite h ρ | k ρ = refl

-- The substitutions themselves compose as syntax, not merely up to ∼.
private
  embed : ∀ {n} → Seed n → Body n
  embed (end b) = bare (emit b)
  embed (ask i p q) = call i (embed p) (embed q)

  embedded : ∀ {n} (t p q : Seed n) → apply (embed t) p q ≡ t
  embedded (end b) p q = refl
  embedded (ask i u v) p q rewrite embedded u p q | embedded v p q = refl

  fill : ∀ {n} → Body n → Body n → Body n → Body n
  fill (bare c) u v = pick (λ b → bare (emit b)) c u v
  fill (call i l r) u v = call i (fill l u v) (fill r u v)

  filled : ∀ {n} (t u v : Body n) p q →
           apply (fill t u v) p q ≡ apply t (apply u p q) (apply v p q)
  filled (bare first) u v p q = refl
  filled (bare second) u v p q = refl
  filled (bare (emit b)) u v p q = refl
  filled (call i l r) u v p q rewrite filled l u v p q | filled r u v p q = refl

  replace : ∀ {m n} → Sub m n → Body m → Body n
  replace σ (bare first) = bare first
  replace σ (bare second) = bare second
  replace σ (bare (emit false)) = bare (emit false)
  replace σ (bare (emit true)) = embed (neutral σ)
  replace σ (call i l r) = fill (body σ i) (replace σ l) (replace σ r)

  inside : ∀ {m n} (σ : Sub m n) t p q →
           sub σ (apply t p q) ≡ apply (replace σ t) (sub σ p) (sub σ q)
  inside σ (bare first) p q = refl
  inside σ (bare second) p q = refl
  inside σ (bare (emit false)) p q = refl
  inside σ (bare (emit true)) p q = sym (embedded (neutral σ) (sub σ p) (sub σ q))
  inside σ (call i l r) p q
    rewrite filled (body σ i) (replace σ l) (replace σ r) (sub σ p) (sub σ q)
          | inside σ l p q | inside σ r p q = refl

compose : ∀ {n m k} → Sub n m → Sub m k → Sub n k
compose σ τ = images (sub τ (neutral σ)) (λ i → replace τ (body σ i))

composes : ∀ {n m k} (σ : Sub n m) (τ : Sub m k) t →
           sub τ (sub σ t) ≡ sub (compose σ τ) t
composes σ τ (end false) = refl
composes σ τ (end true) = refl
composes σ τ (ask i p q)
  rewrite inside τ (body σ i) (sub σ p) (sub σ q)
        | composes σ τ p | composes σ τ q = refl

-- For maximality only the substitutions closing all selector premises
-- while preserving z are needed. No factoring of arbitrary maps or
-- assumption of substitutivity at the object-language level is used.
closing : ∀ {n} → Assignment n → Sub n zero
closing ρ = images (end true) (λ i → bare (ρ i))

closed : ∀ {n} (ρ : Assignment n) t → sub (closing ρ) t ≡ end (read ρ t)
closed ρ (end false) = refl
closed ρ (end true) = refl
closed ρ (ask i p q) with ρ i
... | first = closed ρ p
... | second = closed ρ q
... | emit b = refl

module Cut (R : ∀ {n} → Seed n → Seed n → Set)
           (reflect : ∀ {a b} → R {zero} (end a) (end b) → a ≡ b)
           (test : ∀ {n} (ρ : Assignment n) {p q} → R p q →
                   R (sub (closing ρ) p) (sub (closing ρ) q)) where
  private
    reflects-test : ∀ {n} (ρ : Assignment n) p q →
                    R (sub (closing ρ) p) (sub (closing ρ) q) → read ρ p ≡ read ρ q
    reflects-test ρ p q rewrite closed ρ p | closed ρ q = reflect

  largest : ∀ {n} (p q : Seed n) → R p q → p ∼ q
  largest p q h ρ = reflects-test ρ p q (test ρ h)

-- Position relative to the projection quotient and to raw syntax.
private
  projection : Bool → Op
  projection false = first
  projection true = second

  restricted : ∀ {n} (x : Env n) t →
               read (λ i → projection (lookup i x)) t ≡ result t x
  restricted x (end false) = refl
  restricted x (end true) = refl
  restricted x (ask i p q) with lookup i x
  ... | false = restricted x p
  ... | true = restricted x q

forget : ∀ {n} (p q : Seed n) → p ∼ q → p ≈ q
forget p q h x = trans (sym (restricted x p))
  (trans (h (λ i → projection (lookup i x))) (restricted x q))

-- The two seeds in Constant agree under every projection but are
-- separated by the legal body which ignores both inputs and emits z.
projections-agree : Constant.u ≈ Constant.v
projections-agree = Constant.agree

structural-separates : ¬ (Constant.u ∼ Constant.v)
structural-separates h with h (λ _ → emit true)
... | ()

from-syntax : ∀ {n} {p q : Seed n} → p ≡ q → p ∼ q
from-syntax refl ρ = refl

-- For a repeated selector both projections are idempotent, and any
-- constant is repeated unchanged. A generic application retains a node.
module Repeat where
  u v : Seed 1
  u = ask fzero (end false) (end true)
  v = ask fzero u u

  agree : u ∼ v
  agree ρ with ρ fzero
  ... | first = refl
  ... | second = refl
  ... | emit b = refl

  distinct : ¬ (u ≡ v)
  distinct ()

-- Ground control. First close selectors, then close the remaining
-- neutral. The two original endpoint labels no longer separate.
ground : Sub zero zero
ground = images (end false) (λ ())

collapsed : ∀ {n} (ρ : Assignment n) t → sub ground (sub (closing ρ) t) ≡ end false
collapsed ρ t rewrite closed ρ t with read ρ t
... | false = refl
... | true = refl
