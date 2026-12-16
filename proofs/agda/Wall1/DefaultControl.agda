{-# OPTIONS --safe --without-K #-}

-- Scope of the DEFAULT observation in RelatedEvidence. In that model
-- the code map 'take' for a function discards the incoming tree and
-- supplies the designated value of the codomain. This is a semantic
-- interpretation, not a reduction rule of the public Unit checker.
module Wall1.DefaultControl where

open import Agda.Primitive using (lzero)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Bool using (true; false)
open import Agda.Builtin.Sigma using (Σ; _,_; snd)
open import LawV2.SelfContainmentGenerativity using (¬_; cong; ⊥)
open import Wall1.OpenNormalization using (star; z; R; ask)
open import Wall1.RelatedEvidence
import Wall1.EvidenceDepth as E
import Wall1.TiedEvidence as T

-- First eliminate into Q(t) → Q(*), then eliminate into Q(a) → Q(t)
-- before applying the resulting function to the original evidence.
-- Both eliminations use functions as values.
program : (P : V → Code lzero) (a b : V) → El (P a) → El (P b)
program P a b = fill (λ t → Π (P a) (λ _ → P t)) (backward P a) b

F : ∀ x y → Adapter x y
F x y S P d = program P (eval S x) (eval S y) d

preserves : ∀ x y → Preserves {x} {y} (F x y)
preserves x y S T′ h P Q f b c related =
  Induction.related H K arrow {backward P a} {backward Q a′}
    (down (paired h x)) (paired h y) {b} {c} related
  where
  a = eval S x
  a′ = eval T′ x
  H = λ t → Π (P a) (λ _ → P t)
  K = λ t → Π (Q a′) (λ _ → Q t)
  arrow : ∀ {i j} → Rel i j → Bridge (H i) (K j)
  arrow {i} {j} g = Families.arrows (f (paired h x)) {λ _ → P i} {λ _ → Q j}
    (λ _ → f g)

  L = λ t → Π (P t) (λ _ → P star)
  M = λ t → Π (Q t) (λ _ → Q star)
  reverse : ∀ {i j} → Rel i j → Bridge (L i) (M j)
  reverse {i} {j} g = Families.arrows (f g) {λ _ → P star} {λ _ → Q star}
    (λ _ → f {star} refl)

  down : ∀ {i j} (g : Rel i j) →
    link (reverse g) (backward P i) (backward Q j)
  down g = Induction.related L M reverse {λ d → d} {λ d → d} (λ v → v) g

-- Even allowing all constant small codes and arbitrary endpoints
-- cannot distinguish this program by testing only their defaults.
default-law : ∀ (A : Code lzero) a b →
              program (λ _ → A) a b (base A) ≡ base A
default-law A star star = refl
default-law A z star = refl
default-law A (R x y) star = refl
default-law A (ask i x y) star = refl
default-law A a z = refl
default-law A a (R x y) = refl
default-law A a (ask i x y) = refl

point : ∀ x y S → F x y S (λ _ → unit) star ≡ star
point x y S = default-law unit (eval S x) (eval S y)

Weak : ∀ {x y} → Adapter x y → Set
Weak {x} {y} G = ∀ S → eval S x ≡ eval S y → G S (λ _ → unit) star ≡ star

always : ∀ x y → Σ (Adapter x y) λ G → Σ (Preserves {x} {y} G) λ _ → Weak {x} {y} G
always x y = F x y , preserves x y , (λ S _ → point x y S)

-- The problem is observable even with that very same Unit code:
-- change only the evidence input at a tie created by the erased selector.
tie : eval erased T.u ≡ eval erased T.v
tie = refl

changes-neutral : F T.u T.v erased (λ _ → unit) z ≡ star
changes-neutral = refl

fails-identity : E.Identity {T.u} {T.v} (F T.u T.v) → ⊥
fails-identity keep with cong snd (keep erased tie (λ _ → unit) z)
... | ()

-- The earlier marked-bit obstruction is unaffected.
changes-true : F T.u T.v erased (λ _ → bits) true ≡ false
changes-true = refl

fails-bit : ¬ Keeps {T.u} {T.v} (F T.u T.v)
fails-bit = obstruction (F T.u T.v) (preserves T.u T.v)
