{-# OPTIONS --safe --without-K #-}

module Wall1.ChoiceShape where

-- The order of the six constant programs and the identity, with
-- pointwise comparison. We compare the full orders of environments.
-- The theorem does not exclude a larger carrier with redundant or
-- unused states or a subset selected by an extra eligibility check.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Unit using (tt)
open import Agda.Primitive using (Level)
open import Wall1.PointModel hiding (run)
open import Wall1.PointIso using (antisym)
open import Wall1.SuffixDisplay using (Menu; module Rounded)
open import Wall1.SuffixSize using (_<_ ; strict; module _<_; prepend; past-zero; past-low)
open Frame
open Family
open Code
open Ext
open Ordered
open Rounded
open _<_

private
  variable
    l : Level
    a b c : V

  sym : ∀ {X : Set} {x y : X} → x ≡ y → y ≡ x
  sym refl = refl

  impossible : ∀ {X : Set} → Empty → X
  impossible ()

  data Either (A B : Set) : Set where
    one : A → Either A B
    two : B → Either A B

  around : ∀ v → Either (v ≤ mid) (mid ≤ v)
  around o = one least
  around low = one (lower same)
  around mid = one same
  around red = two (left same)
  around blue = two (right same)
  around high = two (left ltop)

  highest : ∀ v → v ≤ high
  highest o = least
  highest low = lower (left ltop)
  highest mid = left ltop
  highest red = ltop
  highest blue = rtop
  highest high = same

  -- Neither of the half-open intervals (o,mid] and [o,mid)
  -- admits a chain of three distinct comparable values.
  short-top : o < a → a < b → b < c → c ≤ mid → Empty
  short-top x y z p = apart z (antisym (weak z) (chain p
    (past-low (prepend (past-zero x) y))))

  short-base : a < b → b < c → c < mid → Empty
  short-base x y z = apart z (antisym (weak z)
    (past-low (prepend (past-zero (prepend least x)) y)))

data Program : Set where
  hold : V → Program
  ask : Program

run : Program → V → V
run (hold a) v = a
run ask v = v

infix 4 _⊑_
data _⊑_ : Program → Program → Set where
  fixed : a ≤ b → hold a ⊑ hold b
  bottom : hold o ⊑ ask
  top : ask ⊑ hold high
  self : ask ⊑ ask

sound : ∀ {s t} → s ⊑ t → ∀ v → run s v ≤ run t v
sound (fixed p) _ = p
sound bottom _ = least
sound top v = highest v
sound self _ = same

complete : ∀ s t → (∀ v → run s v ≤ run t v) → s ⊑ t
complete (hold a) (hold b) f = fixed (f o)
complete (hold a) ask f with antisym (f o) least
... | refl = bottom
complete ask (hold b) f with antisym (highest b) (f high)
... | refl = top
complete ask ask f = self

private
  under : ∀ {p} → p ⊑ ask → Either (p ≡ hold o) (p ≡ ask)
  under bottom = one refl
  under self = two refl

  above : ∀ {p} → ask ⊑ p → Either (p ≡ hold high) (p ≡ ask)
  above top = one refl
  above self = two refl

  minimum : ∀ p → hold o ⊑ p
  minimum (hold _) = fixed least
  minimum ask = bottom

  maximum : ∀ p → p ⊑ hold high
  maximum (hold x) = fixed (highest x)
  maximum ask = top

-- Even this weaker form suffices. The order classification need only
-- reflect order, preserve order and admit one representative per class.
record Exact (T : Frame l) : Set l where
  field
    label : Env T → Program
    name : Program → Env T
    covers : ∀ p → label (name p) ≡ p
    forward : ∀ x y → rel T x y → label x ⊑ label y
    reflect : ∀ x y → label x ⊑ label y → rel T x y

  compare : ∀ x y {p q} → label x ≡ p → label y ≡ q → p ⊑ q → rel T x y
  compare x y refl refl = reflect x y

  read : ∀ x y {p q} → label x ≡ p → label y ≡ q → rel T x y → p ⊑ q
  read x y refl refl = forward x y
open Exact

-- Empty telescope.
empty : Exact single → Empty
empty s = bad (read s _ _ (covers s ask) (covers s (hold o)) tt)
  where
  bad : ask ⊑ hold o → Empty
  bad ()

-- Nonempty telescope. Only the last display is used, so the prefix
-- can even be an arbitrary preorder and need not have a bottom.
module Last {X : Frame l} (D : Family X) (m : Menu D) (s : Exact (context D)) where
  private
    E = Env (context D)
    I = name s ask
    i = covers s ask

    zero : (x : Env X) → has (fiber D x) o
    zero x = change (has (fiber D x)) (antisym (lower-bound (m x) o) least)
      (inside (m x) o)

    Z M : E → E
    Z x = extend (old x) o (zero (old x))
    M x = extend (old x) mid (closed (fiber D (old x)) (zero (old x)))

    data Middle : V → Set where
      l₁ : Middle low
      l₂ : Middle mid
      l₃ : Middle red

    no-below : Middle a → hold a ⊑ ask → Empty
    no-below l₁ ()
    no-below l₂ ()
    no-below l₃ ()

    no-above : Middle a → ask ⊑ hold a → Empty
    no-above l₁ ()
    no-above l₂ ()
    no-above l₃ ()

    at : V → E
    at a = name s (hold a)

    tagged : ∀ a → label s (at a) ≡ hold a
    tagged a = covers s (hold a)

    step : a < b → rel X (old (at b)) (old (at a)) → new (at a) < new (at b)
    step {a} {b} p q = strict (entry (compare s _ _ (tagged a) (tagged b)
      (fixed (weak p)))) (λ e → reject (read s _ _ (tagged b) (tagged a)
        (both q (change (_≤ new (at a)) e same))))
      where
      reject : hold b ⊑ hold a → Empty
      reject (fixed r) = apart p (antisym (weak p) r)

    lm : low < mid
    lm = strict (lower same) (λ ())
    mr : mid < red
    mr = strict (left same) (λ ())

    -- If Z(I) represents identity then M(I) is the top element.
    -- All three interior constants have the bottom base coordinate
    -- and values in (o,mid].
    module Starts (u : label s (Z I) ≡ ask) where
      bound : label s (M I) ≡ hold high
      bound with above (read s (Z I) (M I) u refl (both (ident X) least))
      ... | one p = p
      ... | two p = impossible (bad (entry (compare s _ _ p u self)))
        where
        bad : mid ≤ o → Empty
        bad (left ())
        bad (right ())

      upto : ∀ x → Ordered x (M I)
      upto x = compare s x (M I) refl bound (maximum _)

      bottom-base : Middle a → label s (Z (at a)) ≡ hold o
      bottom-base {a} h with under (read s (Z (at a)) (Z I) refl u
        (both (base (upto (at a))) same))
      ... | one q = q
      ... | two q = impossible (no-above h
        (read s _ _ q (tagged a) (both (ident X) least)))

      reverse : Middle a → Middle b → rel X (old (at b)) (old (at a))
      reverse p q = base (compare s _ _ (bottom-base q) (bottom-base p) (fixed same))

      positive : o < new (at low)
      positive = strict least (λ e → no-below l₁ (read s (at low) (Z I)
        (tagged low) u (both (base (upto (at low))) (change (_≤ o) e same))))

      failure : Empty
      failure = short-top positive (step lm (reverse l₁ l₂))
        (step mr (reverse l₂ l₃)) (entry (upto (at red)))

    -- Otherwise Z(I) is bottom. The base of I is therefore minimal.
    -- Its value cannot be strictly above mid since M(I) would then
    -- represent bottom despite having a different last coordinate.
    module Inside (u : label s (Z I) ≡ hold o) where
      first : ∀ x → rel X (old I) (old x)
      first x = base (compare s (Z I) x u refl (minimum _))

      bounded : new I ≤ mid
      bounded with around (new I)
      ... | one p = p
      ... | two p with under (read s (M I) I refl i (both (ident X) p))
      ...   | one q = impossible (bad (entry (compare s _ _ q u (fixed same))))
        where
        bad : mid ≤ o → Empty
        bad (left ())
        bad (right ())
      ...   | two q = entry (compare s _ _ i q self)

      -- For an interior constant x, M(x) lies above I. It cannot be
      -- I because x and M(x) are comparable. Thus the base coordinate
      -- is that of the top, and the value lies in [o,mid).
      top-base : Middle a → label s (M (at a)) ≡ hold high
      top-base {a} h with above (read s I (M (at a)) i refl
        (both (first (at a)) bounded))
      ... | one p = p
      ... | two p with around (new (at a))
      ...   | one q = impossible (no-below h
        (read s _ _ (tagged a) p (both (ident X) q)))
      ...   | two q = impossible (no-above h
        (read s _ _ p (tagged a) (both (ident X) q)))

      reverse : Middle a → Middle b → rel X (old (at b)) (old (at a))
      reverse p q = base (compare s _ _ (top-base q) (top-base p) (fixed same))

      below-mid : new (at red) < mid
      below-mid = strict
        (entry (compare s _ _ (tagged red) (top-base l₃) (fixed ltop)))
        (λ e → no-above l₃ (read s I (at red) i (tagged red)
          (both (first (at red)) (change (new I ≤_) (sym e) bounded))))

      failure : Empty
      failure = short-base (step lm (reverse l₁ l₂))
        (step mr (reverse l₂ l₃)) below-mid

  impossible-shape : Empty
  impossible-shape with under (read s (Z I) I refl i (both (ident X) least))
  ... | one p = Inside.failure p
  ... | two p = Starts.failure p
