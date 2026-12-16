{-# OPTIONS --safe --without-K #-}

-- A single depth-dependent terminal test that reflects existence
-- of direct generic predicate programs after erasure of the old mark.
module Wall1.HandoffTest where

open import Agda.Builtin.Nat using (Nat; suc; zero)
open import Agda.Builtin.Equality using (_≡_; refl)
open import LawV2.SelfContainmentGenerativity using
  (fzero; ¬_; ⊥; ⊥-elim; _≤_; _<_; z≤n; s≤s; ≤-refl; ≤-trans;
   _×_; _,_; cong; sym; trans)
open import Wall1.OpenNormalization
open import Wall1.DirectedEvidence
import Wall1.TerminalEvidence as E
import Wall1.ContextualReceipt as C
module V = C.Verification
open import Wall1.ReverseOrder using (inc)

private
  variable
    i j k : Nat
    a b x y : Term 1
    p q r s : Term zero

-- Bound only the number of right turns at R nodes, allowing an
-- extra unit at a selector. Left edges and selector arguments do not
-- consume any of the bound. The inputs to reflection are normal.
data Short : Nat → Term 1 → Set where
  leaf : Short k star
  node : Short (suc k) a → Short k b → ¬ (b ≡ star) → Short (suc k) (R a b)
  slot : Short (suc k) a → Short (suc k) b → Short (suc k) (ask fzero a b)

maximum : Nat → Nat → Nat
maximum zero i = i
maximum (suc i) zero = suc i
maximum (suc i) (suc j) = suc (maximum i j)

left : ∀ i j → i ≤ maximum i j
left zero j = z≤n
left (suc i) zero = ≤-refl
left (suc i) (suc j) = s≤s (left i j)

right : ∀ i j → j ≤ maximum i j
right zero j = ≤-refl
right (suc i) zero = z≤n
right (suc i) (suc j) = s≤s (right i j)

height : Term 1 → Nat
height star = 0
height z = 0
height (R a b) = maximum (height a) (suc (height b))
height (ask _ a b) = maximum 1 (maximum (height a) (height b))

private
  glue : Short (suc k) a → Short k b → Short (suc k) (contract a b)
  glue h leaf = h
  glue h (node l r e) = node h (node l r e) (λ ())
  glue h (slot l r) = node h (slot l r) (λ ())

short : ∀ x → height x ≤ k → Short k (V.residual x)
short star h = leaf
short z h = leaf
short (R x y) h with ≤-trans (right (height x) (suc (height y))) h
... | s≤s j = glue (short x (≤-trans (left (height x) (suc (height y))) h)) (short y j)
short (ask fzero x y) h with ≤-trans (left 1 (maximum (height x) (height y))) h
... | s≤s j = slot (short x (≤-trans (left (height x) (height y)) ij))
                   (short y (≤-trans (right (height x) (height y)) ij))
  where ij = ≤-trans (right 1 (maximum (height x) (height y))) h

L : Nat → Term zero → Term zero
L zero t = t
L (suc k) t = R star (L k t)

-- No padding match can cross a marked delimiter at the wrong depth.
private
  not-pt : z ⊑ p → ¬ (L i p ⊑ star)
  not-pt {i = zero} h k with cut-down h k
  ... | ()
  not-pt {i = suc i} h ()

  aligned : ∀ i j → z ⊑ p → i < j → ¬ (L i p ⊑ L j q)
  aligned zero (suc j) h lt e with cut-down h e
  ... | skip ()
  aligned (suc i) (suc j) h (s≤s lt) (skip ())
  aligned (suc i) (suc j) h (s≤s lt) (keep _ e) = aligned i j h lt e

  strip : ∀ j → (u v : Term zero) → z ⊑ u → L j u ⊑ L j v → u ⊑ v
  strip zero u v h e = e
  strip (suc j) u v h (skip ())
  strip (suc j) u v h (keep _ e) = strip j u v h e

module Guard (k : Nat) where
  m = suc (suc k)
  last : Term zero → Term zero
  last v = R v (L k z)
  fields : Term zero → Term zero → Term zero
  fields u v = R u (last v)
  tagged : Term zero → Term zero → Term zero
  tagged u v = R z (fields u v)
  box : Term zero → Term zero → Term zero
  box u v = R z (L m (tagged u v))

  private
    wrap : Nat → Body zero → Body zero
    wrap zero b = b
    wrap (suc j) b = rec point (wrap j b)

    wraps : ∀ j b x y → apply (wrap j b) x y ≡ L j (apply b x y)
    wraps zero b x y = refl
    wraps (suc j) b x y rewrite wraps j b x y = refl

    inside-box = rec neutral (rec first (rec second (wrap k neutral)))

  test-body : Body zero
  test-body = rec neutral (wrap m inside-box)

  test : Sub 1 zero
  test = images z (λ _ → test-body)

  code : Term 1 → Term zero
  code star = star
  code z = z
  code (R x y) = R (code x) (code y)
  code (ask fzero x y) = box (code x) (code y)

  presents : ∀ x → sub test x ≡ code x
  presents star = refl
  presents z = refl
  presents (R x y) rewrite presents x | presents y = refl
  presents (ask fzero x y) rewrite presents x | presents y
    | wraps m inside-box (code x) (code y) | wraps k neutral (code x) (code y) = refl

  private
    alive : ∀ j p → ¬ (p ≡ star) → ¬ (L j p ≡ star)
    alive zero p h e = h e
    alive (suc j) p h ()

    stay : ∀ (a t : Term zero) → ¬ (t ≡ star) → contract a t ≡ R a t
    stay a star h = ⊥-elim (h refl)
    stay a z h = refl
    stay a (R _ _) h = refl

    normalized : ∀ j p → ¬ (p ≡ star) → nf p ≡ p → nf (L j p) ≡ L j p
    normalized zero p h e = e
    normalized (suc j) p h e rewrite normalized j p h e = stay star (L j p) (alive j p h)

    tagged-nf : ∀ x y → nf x ≡ x → nf y ≡ y → nf (tagged x y) ≡ tagged x y
    tagged-nf x y a b rewrite a | b | normalized k z (λ ()) refl
      | stay y (L k z) (alive k z (λ ())) = refl

    packed : ∀ x y → nf x ≡ x → nf y ≡ y → nf (box x y) ≡ box x y
    packed x y a b = trans (cong (contract z) (normalized m (tagged x y) (λ ()) (tagged-nf x y a b))) refl

    nonpoint : ∀ x → ¬ (x ≡ star) → ¬ (code x ≡ star)
    nonpoint star h e = h refl
    nonpoint z h ()
    nonpoint (R _ _) h ()
    nonpoint (ask fzero _ _) h ()

  normal : Short i x → nf (code x) ≡ code x
  normal leaf = refl
  normal (node {b = b} h j n) rewrite normal h | normal j = stay _ (code b) (nonpoint b n)
  normal (slot {a = a} {b} h j) = packed (code a) (code b) (normal h) (normal j)

  private
    -- A nonpoint image cannot hide inside longer empty padding.
    low : Short i x → ¬ (x ≡ star) → ∀ j → i ≤ j → ¬ (code x ⊑ L j p)
    low leaf n j h e = n refl
    low (node l r n) _ (suc j) (s≤s h) (skip ())
    low (node l r n) _ (suc j) (s≤s h) (keep _ q) = low r n j h q
    low (slot l r) _ (suc j) (s≤s h) (skip ())
    low (slot l r) _ (suc j) (s≤s h) (keep () _)

    -- Conversely, a padded delimiter has to reach the start of a
    -- box at exactly the intended depth. No earlier R can fake it.
    high : Short i x → ∀ j → i ≤ j → j ≤ m → z ⊑ p → ¬ (L j p ⊑ code x)
    high leaf j h g d e = not-pt {i = j} d e
    high (node l r n) (suc j) (s≤s h) g d (skip e) = high l (suc j) (s≤s h) g d e
    high (node l r n) (suc j) (s≤s h) g d (keep _ e) = high r j h (≤-trans inc g) d e
    high (slot l r) (suc j) (s≤s h) g d (skip ())
    high (slot {a = a} {b} l r) (suc j) (s≤s h) g d (keep _ e) =
      aligned {q = tagged (code a) (code b)} j m d g e

    -- The two fields cannot be skipped into the encoded argument of
    -- another field. The tail of k points and the prefix of m points
    -- must differ by at least two.
    not-last : Short i x → i ≤ k → ¬ (last p ⊑ code x)
    not-last leaf h ()
    not-last (node l r n) h (skip e) = not-last l h e
    not-last (node l r n) h (keep _ e) =
      high r k (≤-trans inc h) (≤-trans inc inc) mark e
    not-last (slot l r) h (skip ())
    not-last (slot {a = a} {b} l r) h (keep _ e) =
      aligned {q = tagged (code a) (code b)} k m mark inc e

    not-fields : Short i x → i ≤ k → ¬ (fields p q ⊑ code x)
    not-fields leaf h ()
    not-fields (node l r n) h (skip e) = not-fields l h e
    not-fields (node l r n) h (keep _ e) = not-last r (≤-trans inc h) e
    not-fields (slot l r) h (skip ())
    not-fields (slot l r) h (keep _ (skip ()))
    not-fields (slot {a = a} {b} l r) h (keep _ (keep _ e)) =
      aligned {q = tagged (code a) (code b)} k (suc k) mark ≤-refl e

    contents : Short i x → Short i y → i ≤ k →
               tagged p q ⊑ tagged (code x) (code y) → (p ⊑ code x) × (q ⊑ code y)
    contents l r h (skip ())
    contents l r h (keep _ (skip e)) = ⊥-elim (not-fields l h e)
    contents l r h (keep _ (keep a (skip e))) = ⊥-elim (not-last r h e)
    contents l r h (keep _ (keep a (keep b _))) = a , b

    unpack : Short i x → Short i y → i ≤ k →
             box p q ⊑ box (code x) (code y) → (p ⊑ code x) × (q ⊑ code y)
    unpack l r h (skip ())
    unpack {x = x} {y} {p} {q} l r h (keep _ e) = contents l r h
      (strip m (tagged p q) (tagged (code x) (code y)) (skip mark) e)

  reflect : Short i x → Short j y → i ≤ k → j ≤ k → code x ⊑ code y → x ⊑ y
  reflect leaf _ _ _ e = bottom
  reflect (node l r n) leaf _ _ ()
  reflect (slot l r) leaf _ _ ()
  reflect h@(node _ _ _) (node l r n) a b (skip e) = skip (reflect h l a b e)
  reflect h@(slot _ _) (node l r n) a b (skip e) = skip (reflect h l a b e)
  reflect (node h g w) (node l r n) a b (keep u v) =
    keep (reflect h l a b u) (reflect g r (≤-trans inc a) (≤-trans inc b) v)
  reflect (node h g w) (slot l r) a b (skip ())
  reflect (node h g w) (slot {a = u} {b = v} l r) a b (keep _ e) =
    ⊥-elim (low {p = tagged (code u) (code v)} g w m
      (≤-trans inc (≤-trans a (≤-trans inc inc))) e)
  reflect (slot {a = u} {b = v} h g) (node l r n) a b (keep _ e) =
    ⊥-elim (high r m (≤-trans inc (≤-trans b (≤-trans inc inc))) ≤-refl
      (skip {t = fields (code u) (code v)} mark) e)
  reflect (slot {a = u} {b = v} h g) (slot l r) a b e
    with unpack {p = code u} {q = code v} l r b e
  ... | left-ok , right-ok = pair fzero (reflect h l a b left-ok) (reflect g r a b right-ok)

  selected : ∀ x → height x ≤ k →
             nf (sub (compose V.forget test) x) ≡ code (V.residual x)
  selected x h = trans (cong nf (sym (composes V.forget test x)))
    (trans (stable test (sub V.forget x))
      (trans (cong nf (presents (V.residual x))) (normal (short x h))))

  inspect : ∀ x y → height x ≤ k → height y ≤ k →
            E.Delivers (sub (compose V.forget test) x) (sub (compose V.forget test) y) →
            sub V.forget x ↝ sub V.forget y
  inspect x y h g e = realize (sub V.forget x) (sub V.forget y)
    (reflect (short x h) (short y g) ≤-refl ≤-refl actual)
    where
    actual : code (V.residual x) ⊑ code (V.residual y)
    actual rewrite sym (selected x h) | sym (selected y g) =
      prune (E.read {sub (compose V.forget test) x} {sub (compose V.forget test) y} e)

-- No generic or compatible family of solutions in the premise. Even
-- separately supplied existence for all terminal operations suffices.
Terminal : Term 1 → Term 1 → Sub 1 zero → Set
Terminal x y σ = E.Delivers (sub (compose V.forget σ) x) (sub (compose V.forget σ) y)

challenge : Term 1 → Term 1 → Sub 1 zero
challenge x y = Guard.test (maximum (height x) (height y))

lift-one : ∀ x y → Terminal x y (challenge x y) → sub V.forget x ↝ sub V.forget y
lift-one x y = Guard.inspect (maximum (height x) (height y)) x y
                 (left (height x) (height y)) (right (height x) (height y))

lift-all : ∀ x y → (∀ σ → Terminal x y σ) → sub V.forget x ↝ sub V.forget y
lift-all x y h = lift-one x y (h (challenge x y))

specialize : ∀ x y → sub V.forget x ↝ sub V.forget y → ∀ σ → Terminal x y σ
specialize x y h σ = E.build
  (change (composes V.forget σ x) (composes V.forget σ y) (reindex σ h))

-- Decide the open obligation or produce a particular terminal
-- substitution for which NO direct term can inhabit the target.
open import Agda.Builtin.Sigma using (Σ; _,_)
open import LawV2.SelfContainmentGenerativity using (_⊎_; inl; inr)

alternative : ∀ x y → (sub V.forget x ↝ sub V.forget y) ⊎
                       (Σ (Sub 1 zero) λ σ → ¬ Terminal x y σ)
alternative x y with decide (sub V.forget x) (sub V.forget y)
... | inl h = inl h
... | inr k = inr (challenge x y , (λ e → k (lift-one x y e)))
