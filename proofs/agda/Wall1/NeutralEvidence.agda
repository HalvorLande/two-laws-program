{-# OPTIONS --safe --without-K #-}

-- A second interpretation of the higher types. Preserve the tree of
-- a stuck elimination when a function is applied or a pair projected.
-- This change makes Unit itself a separating test for a related adapter.
module Wall1.NeutralEvidence where

open import Agda.Primitive using (Level; lzero; lsuc; _⊔_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.SelfContainmentGenerativity using (fzero; ¬_; ⊥-elim; cong; trans; sym)
open import Wall1.OpenNormalization using (star; z; R; ask; _≈_; complete; nf; sound)
open import Wall1.RelatedEvidence using
  (V; Code; code; El; emit; take; Family; unit; universe; fill; Rel; collapse;
   Op; mate; actual; erased; linked; eval; paired; Adapter)
import Wall1.TiedEvidence as T

private
  variable
    i j : Level

-- Unit induction only consumes a tree in its nonpoint branch. The
-- induction at the point returns the supplied base directly.
record Bridge (A : Code i) (B : Code j) : Set (lsuc (i ⊔ j)) where
  constructor bridge
  field
    link : El A → El B → Set (i ⊔ j)
    out : ∀ {x y} → link x y → Rel (emit A x) (emit B y)
    into : ∀ {p q} → Rel p q → ¬ (q ≡ star) → link (take A p) (take B q)
open Bridge public

unit-link : Bridge unit unit
unit-link = bridge Rel (λ h → h) (λ h _ → h)

universe-link : ∀ {A B : Code i} → Bridge A B → Bridge (universe A) (universe B)
universe-link e = bridge Bridge (λ _ → refl) (λ _ _ → e)

Π : ∀ (A : Code i) → Family A j → Code (i ⊔ j)
Π A P = code ((x : El A) → El (P x)) (λ _ → star) (λ t x → take (P x) t)

Sum : ∀ (A : Code i) → Family A j → Code (i ⊔ j)
Sum A P = code (Σ (El A) (λ x → El (P x))) (λ _ → star)
  (λ t → take A t , take (P (take A t)) t)

module Families {A B : Code i} (a : Bridge A B)
                {P : Family A j} {Q : Family B j}
                (f : ∀ {x y} → link a x y → Bridge (P x) (Q y)) where
  arrows : Bridge (Π A P) (Π B Q)
  link arrows u v = ∀ {x y} (h : link a x y) → link (f h) (u x) (v y)
  out arrows h = refl
  into arrows {p} e n h = into (f h) {p} e n

  pairs : Bridge (Sum A P) (Sum B Q)
  link pairs u v = Σ (link a (fst u) (fst v)) λ h → link (f h) (snd u) (snd v)
  out pairs _ = refl
  into pairs {p} e n = into a {p} e n , into (f (into a {p} e n)) {p} e n

module Induction (P Q : V → Code i)
                 (f : ∀ {x y} → Rel x y → Bridge (P x) (Q y)) where
  related : ∀ {b c} → link (f {star} refl) b c → ∀ {x y} (h : Rel x y) →
            link (f h) (fill P b x) (fill Q c y)
  related h {star} refl = h
  related {b} h {z} refl =
    into (f {z} refl) {R (emit (P star) b) z} (cong (λ v → R v z) (out (f {star} refl) h)) (λ ())
  related {b} h {R a t} refl =
    into (f {R a t} refl) {R (emit (P star) b) (R a t)}
      (cong (λ v → R v (collapse (R a t))) (out (f {star} refl) h)) (λ ())
  related {b} h {ask i x y} refl =
    into (f {ask i x y} refl) {R (emit (P star) b) (ask i x y)}
      (cong (λ v → R v z) (out (f {star} refl) h)) (λ ())

Preserves : ∀ {x y} → Adapter x y → Set₁
Preserves {x} {y} F = ∀ (S T : Op) (h : mate S T)
  (P Q : V → Code lzero) (f : ∀ {a b} → Rel a b → Bridge (P a) (Q b))
  (b : El (P (eval S x))) (c : El (Q (eval T x))) →
  link (f (paired h x)) b c → link (f (paired h y)) (F S P b) (F T Q c)

-- Constant Unit as the evidence code in BOTH worlds. A right point
-- may cross only at the designated left index. The nonpoint branch
-- never needs permission to introduce such a point.
private
  mark : ∀ (s : V) {a b} → Rel a b → Bridge unit unit
  link (mark s {a} _) l r = Σ (Rel l r) λ _ → r ≡ star → s ≡ a
  out (mark _ _) = fst
  into (mark _ _) e non = e , (λ eq → ⊥-elim (non eq))

  evaluates : ∀ x → eval actual x ≡ nf x
  evaluates star = refl
  evaluates z = refl
  evaluates (R x y) rewrite evaluates x | evaluates y = refl
  evaluates (ask fzero x y) rewrite evaluates x | evaluates y = refl

forced : ∀ x y (F : Adapter x y) → Preserves {x} {y} F →
         F erased (λ _ → unit) star ≡ star → x ≈ y
forced x y F respects observed = complete x y (trans (sym (evaluates x))
  (trans (snd (respects actual erased linked (λ _ → unit) (λ _ → unit)
                      (mark (eval actual x)) star star (refl , (λ _ → refl))) observed)
         (evaluates y)))

-- Same two eliminations as DefaultControl. The result depends only
-- on the endpoints (for fixed family and evidence). It still need
-- not be the identity at an equal nonpoint index.
backward : (P : V → Code lzero) → ∀ a → El (P a) → El (P star)
backward P a = fill (λ t → Π (P t) (λ _ → P star)) (λ d → d) a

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
  arrow {i} {j} g = Families.arrows (f (paired h x)) {λ _ → P i} {λ _ → Q j} (λ _ → f g)

  L = λ t → Π (P t) (λ _ → P star)
  M = λ t → Π (Q t) (λ _ → Q star)
  reverse : ∀ {i j} → Rel i j → Bridge (L i) (M j)
  reverse {i} {j} e = Families.arrows (f e) {λ _ → P star} {λ _ → Q star} (λ _ → f {star} refl)
  down : ∀ {i j} (e : Rel i j) → link (reverse e) (backward P i) (backward Q j)
  down e = Induction.related L M reverse {λ d → d} {λ d → d} (λ z → z) e

at-constructor : ∀ P d → program P star star d ≡ d
at-constructor P d = refl

at-tie : F T.u T.v erased (λ _ → unit) star ≡ R star z
at-tie = refl

no-identity : (g : Adapter T.u T.v) → Preserves {T.u} {T.v} g →
              ¬ (g erased (λ _ → unit) star ≡ star)
no-identity g ok e with sound (forced T.u T.v g ok e)
... | ()
