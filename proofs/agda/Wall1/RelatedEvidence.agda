{-# OPTIONS --safe --without-K #-}

-- A two-world test for the identity-on-ties requirement. Both worlds
-- support dependent products and sums. The comparison collapses the
-- selector to a constant while still reflecting the constructor.
-- This is a semantic obstruction for relation-preserving operations.
-- No completeness or normalization of the Rust kernel is used.
module Wall1.RelatedEvidence where

open import Agda.Primitive using (Level; lsuc; _⊔_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Unit using (⊤; tt)
open import Agda.Builtin.Nat using (zero)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.SelfContainmentGenerativity using (fzero; ¬_; sym; trans; cong)
open import Wall1.OpenNormalization using (Term; star; z; R; ask; nf; contract; _≈_; complete; sound)
import Wall1.TiedEvidence as T
import Wall1.ContextualReceipt as C

private
  variable
    i j : Level

-- Use the same carrier in both worlds. The finite trees here are
-- values in a model, not raw expressions accessible to the client.
V = Term 1

collapse : V → V
collapse star = star
collapse z = z
collapse (R a t) = R (collapse a) (collapse t)
collapse (ask _ _ _) = z

-- Related inputs are graphs of collapse at the Unit code. In
-- particular the point can only be paired with the point.
Rel : V → V → Set
Rel a b = collapse a ≡ b

record Code (i : Level) : Set (lsuc i) where
  constructor code
  field
    El : Set i
    emit : El → V
    take : V → El
open Code public

base : (A : Code i) → El A
base A = take A star

record Bridge (A : Code i) (B : Code j) : Set (lsuc (i ⊔ j)) where
  constructor bridge
  field
    link : El A → El B → Set (i ⊔ j)
    out : ∀ {x y} → link x y → Rel (emit A x) (emit B y)
    into : ∀ {p q} → Rel p q → link (take A p) (take B q)
open Bridge public

pointed : ∀ {A : Code i} {B : Code j} (e : Bridge A B) → link e (base A) (base B)
pointed e = into e {star} refl

unit : Code _
unit = code V (λ x → x) (λ x → x)

unit-link : Bridge unit unit
unit-link = bridge Rel (λ h → h) (λ h → h)

-- One universe of codes at every level. For a designated universe
-- point we supply any fixed code with a bridge to itself.
universe : Code i → Code (lsuc i)
universe {i} A = code (Code i) (λ _ → star) (λ _ → A)

universe-link : ∀ {A B : Code i} → Bridge A B → Bridge (universe A) (universe B)
universe-link e = bridge Bridge (λ _ → refl) (λ _ → e)

-- Dependent families may vary arbitrarily, subject to a comparison
-- of the fibres at related arguments.
Family : (A : Code i) → (j : Level) → Set (i ⊔ lsuc j)
Family A j = El A → Code j

Π : ∀ (A : Code i) → Family A j → Code (i ⊔ j)
Π A P = code ((x : El A) → El (P x)) (λ _ → star) (λ _ x → base (P x))

Sum : ∀ (A : Code i) → Family A j → Code (i ⊔ j)
Sum A P = code (Σ (El A) (λ x → El (P x))) (λ _ → star)
               (λ _ → base A , base (P (base A)))

module Families {A B : Code i} (a : Bridge A B)
                {P : Family A j} {Q : Family B j}
                (f : ∀ {x y} → link a x y → Bridge (P x) (Q y)) where
  -- The definitions of the relations give lambda abstraction and
  -- application, pairing and both projections, with pointwise beta.
  arrows : Bridge (Π A P) (Π B Q)
  link arrows u v = ∀ {x y} (h : link a x y) → link (f h) (u x) (v y)
  out arrows h = refl
  into arrows _ h = pointed (f h)

  pairs : Bridge (Sum A P) (Sum B Q)
  link pairs u v = Σ (link a (fst u) (fst v)) λ h → link (f h) (snd u) (snd v)
  out pairs _ = refl
  into pairs _ = pointed a , pointed (f (pointed a))

  apply : ∀ {u v x y} → link arrows u v → (h : link a x y) → link (f h) (u x) (v y)
  apply g h = g h

  second : ∀ {u v} (h : link pairs u v) → link (f (fst h)) (snd u) (snd v)
  second h = snd h

-- Unit induction. At the point the answer is the actual base. At a
-- nonpoint the two code maps supply a value in the requested fibre.
-- For constant Unit this specializes to contract, the normal-form step.
fill : (P : V → Code i) → El (P star) → (t : V) → El (P t)
fill P b star = b
fill P b z = take (P z) (R (emit (P star) b) z)
fill P b (R a t) = take (P (R a t)) (R (emit (P star) b) (R a t))
fill P b (ask i x y) = take (P (ask i x y)) (R (emit (P star) b) (ask i x y))

beta : (P : V → Code i) (b : El (P star)) → fill P b star ≡ b
beta P b = refl

constant : ∀ b t → fill (λ _ → unit) b t ≡ contract b t
constant b star = refl
constant b z = refl
constant b (R _ _) = refl
constant b (ask _ _ _) = refl

module Induction (P Q : V → Code i)
                 (f : ∀ {x y} → Rel x y → Bridge (P x) (Q y)) where
  related : ∀ {b c} → link (f {star} refl) b c → ∀ {x y} (h : Rel x y) →
            link (f h) (fill P b x) (fill Q c y)
  related h {star} refl = h
  related {b} {c} h {z} refl =
    into (f {z} refl) {R (emit (P star) b) z} (cong (λ v → R v z) (out (f {star} refl) h))
  related {b} {c} h {R a t} refl =
    into (f {R a t} refl) {R (emit (P star) b) (R a t)}
      (cong (λ v → R v (collapse (R a t))) (out (f {star} refl) h))
  related {b} {c} h {ask i x y} refl =
    into (f {ask i x y} refl) {R (emit (P star) b) (ask i x y)}
      (cong (λ v → R v z) (out (f {star} refl) h))

-- Arbitrary supplied selectors. At the left input the operation builds
-- one node. At the right input it ignores both arguments and returns z.
Op : Set
Op = V → V → V

mate : Op → Op → Set
mate S T = ∀ {x y p q} → Rel x y → Rel p q → Rel (S x p) (T y q)

actual erased : Op
actual = ask fzero
erased _ _ = z

linked : mate actual erased
linked _ _ = refl

eval : Op → V → V
eval S star = star
eval S z = z
eval S (R x y) = contract (eval S x) (eval S y)
eval S (ask _ x y) = S (eval S x) (eval S y)

private
  step : ∀ x y → Rel (contract x y) (contract (collapse x) (collapse y))
  step x star = refl
  step x z = refl
  step x (R _ _) = refl
  step x (ask _ _ _) = refl

  respect : ∀ {x y a b} → Rel x a → Rel y b → Rel (contract x y) (contract a b)
  respect {x} {y} refl refl = step x y

  run : ∀ p → eval actual p ≡ nf p
  run star = refl
  run z = refl
  run (R x y) rewrite run x | run y = refl
  run (ask fzero x y) rewrite run x | run y = refl

paired : ∀ {S T} → mate S T → ∀ p → Rel (eval S p) (eval T p)
paired h star = refl
paired h z = refl
paired h (R x y) = respect (paired h x) (paired h y)
paired h (ask fzero x y) = h (paired h x) (paired h y)

open import Agda.Primitive using (lzero)

-- Quantify over opaque small Q. The condition required of an operation
-- is just preservation of related inputs, with no assumption about its
-- implementation, length or proof syntax.
Adapter : V → V → Set₁
Adapter x y = (S : Op) (Q : V → Code lzero) → El (Q (eval S x)) → El (Q (eval S y))

Preserves : ∀ {x y} → Adapter x y → Set₁
Preserves {x} {y} F = ∀ (S T : Op) (h : mate S T)
  (P Q : V → Code lzero) (f : ∀ {a b} → Rel a b → Bridge (P a) (Q b))
  (b : El (P (eval S x))) (c : El (Q (eval T x))) →
  link (f (paired h x)) b c → link (f (paired h y)) (F S P b) (F T Q c)

bits : Code lzero
bits = code Bool (λ _ → star) (λ _ → false)

-- An independent evidence marker may reach the right side only at
-- the designated left index. Every default value is still related.
private
  data Allowed (a b : V) : Bool → Set where
    ordinary : Allowed a b false
    marked : a ≡ b → Allowed a b true

  family : ∀ x {a b} → Rel a b → Bridge bits bits
  link (family x {a} h) _ c = Allowed x a c
  out (family x h) _ = refl
  into (family x h) _ = ordinary

  detect : ∀ {a b c} → Allowed a b c → c ≡ true → a ≡ b
  detect (marked e) refl = e

-- Only the constant-bit family and one marked input need be tested.
-- Crucially the selector need not commute with arbitrary recodings;
-- it participates only through the displayed relation.
forced : ∀ x y (F : Adapter x y) → Preserves {x} {y} F →
         F erased (λ _ → bits) true ≡ true → x ≈ y
forced x y F par keep = complete x y (trans (sym (run x))
  (trans (detect (par actual erased linked (λ _ → bits) (λ _ → bits)
                      (family (eval actual x)) true true (marked refl)) keep) (run y)))

-- A generic program keeping the original evidence at all ties must
-- in particular preserve this bit when the selector becomes constant.
Keeps : ∀ {x y} → Adapter x y → Set
Keeps {x} {y} F = eval erased x ≡ eval erased y → F erased (λ _ → bits) true ≡ true

obstruction : ∀ (F : Adapter T.u T.v) → Preserves {T.u} {T.v} F → ¬ Keeps {T.u} {T.v} F
obstruction F par h with sound (forced T.u T.v F par (h refl))
... | ()

-- Supplying SOME new evidence works even in this very model.
-- Eliminate into the negative motive Q(t) → Q(*) with identity seed.
backward : (P : V → Code lzero) (x : V) → El (P x) → El (P star)
backward P x = fill (λ t → Π (P t) (λ _ → P star)) (λ d → d) x

adapt : ∀ x y → Adapter x y
adapt x y S P d = fill P (backward P (eval S x) d) (eval S y)

valid : ∀ x y → Preserves {x} {y} (adapt x y)
valid x y S T h P Q f b c related = Induction.related P Q f
    (down (paired h x) related) (paired h y)
  where
  F = λ t → Π (P t) (λ _ → P star)
  G = λ t → Π (Q t) (λ _ → Q star)
  arrow : ∀ {a b} → Rel a b → Bridge (F a) (G b)
  arrow {a} {b} e = Families.arrows (f e) {λ _ → P star} {λ _ → Q star} (λ _ → f {star} refl)
  down : ∀ {a b u v} (e : Rel a b) → link (f e) u v →
         link (f {star} refl) (backward P a u) (backward Q b v)
  down {a} {b} {u} {v} e k = Induction.related F G arrow
    {λ d → d} {λ d → d} (λ z → z) e {u} {v} k

changes : adapt T.u T.v erased (λ _ → bits) true ≡ false
changes = refl
