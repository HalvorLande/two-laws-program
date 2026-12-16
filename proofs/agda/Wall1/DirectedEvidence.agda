{-# OPTIONS --safe --without-K #-}

-- One evidence input d : Q(x). How far can a direct expression take
-- it if only inhabitation of Q(y) is required? Q is an opaque family.
module Wall1.DirectedEvidence where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import LawV2.SelfContainmentGenerativity using
  (Fin; fzero; fsuc; _⊎_; inl; inr; ¬_; ⊥-elim; _≤_; _<_; z≤n; s≤s; ≤-refl; ≤-trans; cong; sym; trans)
open import Wall1.OpenNormalization
import Wall1.ReverseOrder as O

private
  variable
    n m : Nat
    a b c d t x y u v : Term n

-- A motive is Q(A[-]) for a first-order expression A. We use the
-- existing body syntax: first is bound, second is filled by the point.
at : Body n → Term n → Term n
at A t = apply A t star

infix 4 _↝_
data _↝_ {n : Nat} : Term n → Term n → Set where
  cast : ∀ {x y} → x ≈ y → x ↝ y
  use : (A : Body n) (t : Term n) → at A star ↝ at A t
  then-do : ∀ {x y t} → x ↝ y → y ↝ t → x ↝ t

forward : (t : Term n) → star ↝ t
forward = use first

change : x ≡ a → y ≡ b → x ↝ y → a ↝ b
change refl refl h = h

-- The motive language is closed under composition.
through : (A : Body n) → x ↝ y → at A x ↝ at A y
through A (cast h) = cast (respects A h same)
through A (use B t) =
  change (filled A B point star star) (filled A B point t star)
         (use (fill A B point) t)
through A (then-do h k) = then-do (through A h) (through A k)

map-R : a ↝ b → x ↝ y → R a x ↝ R b y
map-R {a = a} {b} {x} {y} h k = then-do
  (change (cong (R a) (embedded x a star)) (cong (R b) (embedded x b star))
          (through (rec first (embed x)) h))
  (change (cong (λ z′ → R z′ x) (embedded b x star)) (cong (λ z′ → R z′ y) (embedded b y star))
          (through (rec (embed b) first) k))

map-S : (i : Fin n) → a ↝ b → x ↝ y → ask i a x ↝ ask i b y
map-S {a = a} {b} {x} {y} i h k = then-do
  (change (cong (ask i a) (embedded x a star)) (cong (ask i b) (embedded x b star))
          (through (call i first (embed x)) h))
  (change (cong (λ z′ → ask i z′ x) (embedded b x star)) (cong (λ z′ → ask i z′ y) (embedded b y star))
          (through (call i (embed b) first) k))

reindex : (σ : Sub n m) → x ↝ y → sub σ x ↝ sub σ y
reindex σ (cast h) = cast (along σ h)
reindex σ (use A t) = change (sym (applied σ A star star)) (sym (applied σ A t star))
                             (use (replace σ A) (sub σ t))
reindex σ (then-do h k) = then-do (reindex σ h) (reindex σ k)

-- The smaller normal form is obtained by replacing subtrees of the
-- larger one by points and contracting exposed R-nodes. In particular
-- skip deletes the right child and hence its parent, not the base.
infix 4 _⊑_
data _⊑_ {n : Nat} : Term n → Term n → Set where
  bottom : ∀ {t} → star ⊑ t
  mark : z ⊑ z
  skip : ∀ {a x t} → a ⊑ x → a ⊑ R x t
  keep : ∀ {a b x y} → a ⊑ x → b ⊑ y → R a b ⊑ R x y
  pair : ∀ {a b x y} (i : Fin n) → a ⊑ x → b ⊑ y → ask i a b ⊑ ask i x y

self : (x : Term n) → x ⊑ x
self star = bottom
self z = mark
self (R a b) = keep (self a) (self b)
self (ask i a b) = pair i (self a) (self b)

cut-down : a ⊑ b → b ⊑ c → a ⊑ c
cut-down bottom k = bottom
cut-down mark mark = mark
cut-down h (skip k) = skip (cut-down h k)
cut-down (skip h) (keep k l) = skip (cut-down h k)
cut-down (keep h j) (keep k l) = keep (cut-down h k) (cut-down j l)
cut-down (pair i h j) (pair .i k l) = pair i (cut-down h k) (cut-down j l)

private
  right-unit : a ⊑ b → (u : Term n) → a ⊑ contract b u
  right-unit h star = h
  right-unit h z = skip h
  right-unit h (R _ _) = skip h
  right-unit h (ask _ _ _) = skip h

  monotone : a ⊑ b → x ⊑ y → contract a x ⊑ contract b y
  monotone h bottom = right-unit h _
  monotone h mark = keep h mark
  monotone h (keep k l) = keep h (keep k l)
  monotone h (pair i k l) = keep h (pair i k l)
  monotone {a = a} {x = star} h (skip k) = skip h
  monotone {x = z} h (skip k) = keep h (skip k)
  monotone {x = R _ _} h (skip k) = keep h (skip k)
  monotone {x = ask _ _ _} h (skip k) = keep h (skip k)

  grow : (A : Body n) (t : Term n) → nf (at A star) ⊑ nf (at A t)
  grow first t = bottom
  grow second t = bottom
  grow point t = bottom
  grow neutral t = mark
  grow (rec A B) t = monotone (grow A t) (grow B t)
  grow (call i A B) t = pair i (grow A t) (grow B t)

prune : x ↝ y → nf x ⊑ nf y
prune {x = x} (cast e) rewrite sym (sound e) = self (nf x)
prune (use A t) = grow A t
prune (then-do h k) = cut-down (prune h) (prune k)

compile : x ⊑ y → x ↝ y
compile bottom = forward _
compile mark = cast same
compile (skip {x = x} {t} h) = then-do (compile h)
  (then-do (cast (back (beta x))) (map-R (cast same) (forward t)))
compile (keep h k) = map-R (compile h) (compile k)
compile (pair i h k) = map-S i (compile h) (compile k)

realize : (x y : Term n) → nf x ⊑ nf y → x ↝ y
realize x y h = then-do (cast (reduces x))
                  (then-do (compile h) (cast (back (reduces y))))

-- Proper pruning strictly decreases size. Count every node except a
-- point in normal form. The bound is independent of proof syntax.
size : Term n → Nat
size star = 0
size z = 1
size (R a b) = suc (size a + size b)
size (ask i a b) = suc (size a + size b)

data Growth {n} (x : Term n) : Term n → Set where
  equal : Growth x x
  strict : ∀ {y} → size x < size y → Growth x y

private
  bound : Growth a b → size a ≤ size b
  bound equal = ≤-refl
  bound (strict h) = ≤-trans O.inc h

  extra : ∀ i j → i ≤ i + j
  extra zero j = z≤n
  extra (suc i) j = s≤s (extra i j)

  branch : (op : Term n → Term n → Term n) →
           (∀ x y → size (op x y) ≡ suc (size x + size y)) →
           Growth a b → Growth x y → Growth (op a x) (op b y)
  branch op law equal equal = equal
  branch {a = a} {x = x} {y = y} op law equal (strict h) = strict proof
    where
    proof : size (op a x) < size (op a y)
    proof rewrite law a x | law a y = s≤s (O.right (size a) h)
  branch {a = a} {b} {x} {y} op law (strict h) k = strict proof
    where
    plus : ∀ l {i j} → i ≤ j → l + i ≤ l + j
    plus zero h = h
    plus (suc l) h = s≤s (plus l h)
    proof : size (op a x) < size (op b y)
    proof rewrite law a x | law b y = s≤s (≤-trans (O.left h (size x)) (plus (size b) (bound k)))

growth : a ⊑ b → Growth a b
growth {b = star} bottom = equal
growth {b = z} bottom = strict (s≤s z≤n)
growth {b = R _ _} bottom = strict (s≤s z≤n)
growth {b = ask _ _ _} bottom = strict (s≤s z≤n)
growth mark = equal
growth (skip {x = x} {t} h) = strict (s≤s (≤-trans (bound (growth h)) (extra (size x) (size t))))
growth (keep h k) = branch R (λ _ _ → refl) (growth h) (growth k)
growth (pair i h k) = branch (ask i) (λ _ _ → refl) (growth h) (growth k)

antisym : x ⊑ y → y ⊑ x → x ≡ y
antisym h k with growth h
... | equal = refl
... | strict p = ⊥-elim (O.absurd (≤-trans p (bound (growth k))))

cycle : x ↝ y → y ↝ x → x ≈ y
cycle {x = x} {y} h k = complete x y (antisym (prune h) (prune k))

-- Synthesize a program or refute all programs. The two ways of
-- reaching R are genuine alternatives, so a greedy match need not work.
Dec : Set → Set
Dec X = X ⊎ ¬ X

private
  label : (i j : Fin n) → Dec (i ≡ j)
  label fzero fzero = inl refl
  label fzero (fsuc _) = inr (λ ())
  label (fsuc _) fzero = inr (λ ())
  label (fsuc i) (fsuc j) with label i j
  ... | inl refl = inl refl
  ... | inr h = inr (λ { refl → h refl })

  lhs : ∀ {i j : Fin n} → ask i x y ⊑ ask j a b → x ⊑ a
  lhs (pair _ h k) = h

  rhs : ∀ {i j : Fin n} → ask i x y ⊑ ask j a b → y ⊑ b
  rhs (pair _ h k) = k

  test : (y x : Term n) → Dec (x ⊑ y)
  test _ star = inl bottom
  test star z = inr (λ ())
  test star (R _ _) = inr (λ ())
  test star (ask _ _ _) = inr (λ ())
  test z z = inl mark
  test z (R _ _) = inr (λ ())
  test z (ask _ _ _) = inr (λ ())
  test (R a b) z with test a z
  ... | inl h = inl (skip h)
  ... | inr h = inr (λ { (skip p) → h p })
  test (R a b) (ask i x y) with test a (ask i x y)
  ... | inl h = inl (skip h)
  ... | inr h = inr (λ { (skip p) → h p })
  test (R a b) (R x y) with test a (R x y)
  ... | inl h = inl (skip h)
  ... | inr h with test a x | test b y
  ...   | inl p | inl q = inl (keep p q)
  ...   | inr p | _ = inr (λ { (skip u) → h u ; (keep u v) → p u })
  ...   | _ | inr q = inr (λ { (skip u) → h u ; (keep u v) → q v })
  test (ask i a b) z = inr (λ ())
  test (ask i a b) (R _ _) = inr (λ ())
  test (ask i a b) (ask j x y) with label i j
  ... | inr h = inr (λ { (pair .i _ _) → h refl })
  ... | inl refl with test a x | test b y
  ...   | inl p | inl q = inl (pair i p q)
  ...   | inr p | _ = inr (λ h → p (lhs h))
  ...   | _ | inr q = inr (λ h → q (rhs h))

decide : (x y : Term n) → Dec (x ↝ y)
decide x y with test (nf y) (nf x)
... | inl h = inl (realize x y h)
... | inr h = inr (λ p → h (prune p))
