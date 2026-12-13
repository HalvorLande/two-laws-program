{-# OPTIONS --safe --without-K #-}

module Wall1.SuffixDisplay where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Unit using (⊤; tt)
open import Agda.Primitive using (Level; _⊔_; lzero; lsuc)
open import Wall1.PointModel hiding (beta)
open import Wall1.PointIso using (antisym)
open Frame
open Map
open Term
open Family
open Code
open Ext
open Ordered
open Standard
open _⊆_

private
  variable
    l k : Level
    A X Γ Δ : Frame l

  sym : ∀ {l} {X : Set l} {a b : X} → a ≡ b → b ≡ a
  sym refl = refl

-- Ordered contextual model. A point insertion i:A→X with a monotone
-- retraction b choosing an earlier input below the given one. In
-- particular i a ≤ x iff a ≤ b x. Require exactness on standard
-- observations to preserve the designated closed values as well.
record Earlier {A X : Frame l} (i : Map A X) : Set l where
  field
    back : Map X A
    split : (a : Env A) → act back (act i a) ≡ a
    below : (x : Env X) → rel X (act i (act back x)) x
    standard-at : ∀ {x} → std X x → act i (act back x) ≡ x

  greatest : ∀ {a x} → rel X (act i a) x → rel A a (act back x)
  greatest {a} {x} p = change (λ b → rel A b (act back x)) (split a) (mono back p)

  -- Arbitrary result families on the entire later context.
  module Client (C : Family X) (c : Term A (pull C i)) where
    extend-all : Term X C
    value extend-all x = value c (act back x)
    member extend-all x = up (along C (below x)) (member c (act back x))
    increasing extend-all p = increasing c (mono back p)
    canonical extend-all {x} p = change
      (λ y → standard (fiber C y) (value c (act back x))) (standard-at p)
      (canonical c (ground back p))

    beta : ∀ a → value extend-all (act i a) ≡ value c a
    beta a = cong (value c) (split a)
open Earlier

insert : (Γ : Frame l) → Map Γ (U Γ)
insert Γ = section point

initial : (Γ : Frame l) → Earlier (insert Γ)
back (initial Γ) = forget
split (initial Γ) a = refl
below (initial Γ) x = both (ident Γ) least
standard-at (initial Γ) {extend g z tt} p rewrite last p = refl

-- In empty suffix this extension agrees with the plain positive rule.
plain-use : (C : Family (U Γ)) (c : Term Γ (pull C (insert Γ)))
            (z : Term Γ (constant unit)) (g : Env Γ) →
            value (Client.extend-all (initial Γ) C c) (embed Γ g (value z g))
              ≡ value (plain C c z) g
plain-use C c z g = refl

-- Pull back the comparison along one display.
over : (i : Map A X) (D : Family X) → Map (context (pull D i)) (context D)
act (over i D) (extend a v p) = extend (act i a) v p
mono (over i D) p = both (mono i (base p)) (entry p)
ground (over i D) p = ready (ground i (previous p)) (last p)

pair-eq : {D : Family X} (a b : Ext X D) →
          old a ≡ old b → new a ≡ new b → a ≡ b
pair-eq {D = D} (extend x v p) (extend .x .v q) refl refl =
  cong (extend x v) (thin (fiber D x) p q)

-- In a restricted model admit any code with a greatest member below
-- each ambient value. This property is stable under reindexing.
record Rounded (S : Code) : Set where
  field
    cut : V → V
    inside : ∀ d → has S (cut d)
    lower-bound : ∀ d → cut d ≤ d
    greatest-below : ∀ {a d} → has S a → a ≤ d → a ≤ cut d

  fixes : ∀ {a} → has S a → cut a ≡ a
  fixes p = antisym (lower-bound _) (greatest-below p same)
open Rounded

Menu : {X : Frame l} → Family X → Set l
Menu {X = X} D = (x : Env X) → Rounded (fiber D x)

stable : (D : Family X) → Menu D → (f : Map Γ X) → Menu (pull D f)
stable D m f g = m (act f g)

owner : Rounded unit
cut owner v = v
inside owner _ = tt
lower-bound owner _ = same
greatest-below owner _ p = p

-- A proper two-element code and a genuine varying display in this menu.
data End : V → Set where
  start : End o
  next : End mid

two : Code
two = code End (λ { start → next ; next → next }) (λ x → x ≡ o)
           (λ { start start → refl ; next next → refl })

small : Rounded two
cut small o = o
cut small low = o
cut small _ = mid
inside small o = start
inside small low = start
inside small mid = next
inside small red = next
inside small blue = next
inside small high = next
lower-bound small o = same
lower-bound small low = least
lower-bound small mid = same
lower-bound small red = left same
lower-bound small blue = right same
lower-bound small high = left ltop
greatest-below small start _ = least
greatest-below small next same = same
greatest-below small next (left same) = same
greatest-below small next (right same) = same
greatest-below small next (left ltop) = same
greatest-below small next (right rtop) = same

wide : Family Line
fiber wide g = view (new g)
  where
  view : V → Code
  view o = two
  view _ = unit
along wide {y = extend _ o _} p with entry p
... | same = refl-in
... | least = refl-in
... | lower (left ())
... | lower (right ())
... | left ()
... | right ()
along wide {y = extend _ low _} p = incl (λ _ → tt)
along wide {y = extend _ mid _} p = incl (λ _ → tt)
along wide {y = extend _ red _} p = incl (λ _ → tt)
along wide {y = extend _ blue _} p = incl (λ _ → tt)
along wide {y = extend _ high _} p = incl (λ _ → tt)

varies : Menu wide
varies (extend _ o _) = small
varies (extend _ low _) = owner
varies (extend _ mid _) = owner
varies (extend _ red _) = owner
varies (extend _ blue _) = owner
varies (extend _ high _) = owner

-- The construction iterates: its output has the same invariant as
-- its input. It requires no code for the context or function space.
module Step {A X : Frame l} {i : Map A X} (e : Earlier i)
            (D : Family X) (m : Menu D) where
  b = back e

  at : (x : Env X) → Rounded (fiber D (act i (act b x)))
  at x = m (act i (act b x))

  get : Env (context D) → Env (context (pull D i))
  get (extend x v p) = extend (act b x) (cut (at x) v) (inside (at x) v)

  order : ∀ {x y} → Ordered {A = D} x y →
          Ordered {A = pull D i} (get x) (get y)
  order {x} {y} p = both u (greatest-below (at (old y))
    (up (along D (mono i u)) (inside (at (old x)) (new x)))
    (chain (lower-bound (at (old x)) (new x)) (entry p)))
    where u = mono b (base p)

  exact : ∀ {x} → Standard {A = D} x → act (over i D) (get x) ≡ x
  exact {x} p = pair-eq _ _ q (fixes (at (old x))
    (change (λ y → has (fiber D y) (new x)) (sym q) (valid x)))
    where q = standard-at e (previous p)

  next-step : Earlier (over i D)
  act (back next-step) = get
  mono (back next-step) = order
  ground (back next-step) {x} p = ready (ground b (previous p))
    (last (change (Standard {A = D}) (sym (exact p)) p))
  split next-step a = pair-eq _ _ (split e (old a))
    (fixes (at (act i (old a))) (change (λ y → has (fiber D (act i y)) (new a))
      (sym (split e (old a))) (valid a)))
  below next-step x = both (below e (old x)) (lower-bound (at (old x)) (new x))
  standard-at next-step = exact

-- Reindexing the prefix genuinely commutes with the chosen extensions.
-- The square over the point and the square over the return are separate
-- equations. The latter does not follow just by specifying the former.
record Change {A X : Frame l} {P Y : Frame k}
              {i : Map A X} {j : Map P Y} (e : Earlier i) (u : Earlier j)
              (f : Map P A) (g : Map Y X) : Set (l ⊔ k) where
  field
    front : ∀ a → act g (act j a) ≡ act i (act f a)
    rear : ∀ y → act f (act (back u) y) ≡ act (back e) (act g y)

  specializes : (C : Family X) (c : Term A (pull C i))
                (d : Term P (pull (pull C g) j)) →
                (∀ a → value d a ≡ value c (act f a)) →
                ∀ y → value (Client.extend-all u (pull C g) d) y ≡
                      value (Client.extend-all e C c) (act g y)
  specializes C c d ok y rewrite ok (act (back u) y) = cong (value c) (rear y)
open Change

prefix : (σ : Map Δ Γ) → Change (initial Γ) (initial Δ) σ (lift σ)
front (prefix σ) a = refl
rear (prefix σ) y = refl

private
  same-cut : {S T : Code} → S ≡ T → (m : Rounded S) (n : Rounded T) →
             ∀ v → cut m v ≡ cut n v
  same-cut refl m n v = antisym (greatest-below n (inside m v) (lower-bound m v))
                                (greatest-below m (inside n v) (lower-bound n v))

-- Composition with a display preserves BOTH squares, even if the
-- reindexed menu membership is witnessed independently.
module More {A X : Frame l} {P Y : Frame k}
            {i : Map A X} {j : Map P Y} {e : Earlier i} {u : Earlier j}
            {f : Map P A} {g : Map Y X} (φ : Change e u f g)
            (D : Family X) (m : Menu D) (n : Menu (pull D g)) where
  module Here = Step e D m
  module There = Step u (pull D g) n

  old-map : Map (context (pull (pull D g) j)) (context (pull D i))
  act old-map (extend a v p) = extend (act f a) v
    (change (λ x → has (fiber D x) v) (front φ a) p)
  mono old-map p = both (mono f (base p)) (entry p)
  ground old-map {x} p = ready (ground f (previous p))
    (change (λ y → standard (fiber D y) (new x)) (front φ (old x)) (last p))

  again : Change Here.next-step There.next-step old-map (over g D)
  front again a = pair-eq _ _ (front φ (old a)) refl
  rear again y = pair-eq _ _ (rear φ (old y))
    (same-cut (cong (fiber D) eq) (There.at (old y)) (Here.at (act g (old y))) (new y))
    where
    eq : act g (act j (act (back u) (old y))) ≡ act i (act (back e) (act g (old y)))
    eq = chain-eq (front φ (act (back u) (old y))) (cong (act i) (rear φ (old y)))
      where
      chain-eq : ∀ {a b c : Env X} → a ≡ b → b ≡ c → a ≡ c
      chain-eq refl r = r

-- For arbitrary isomorphic presentations of the inclusion, the
-- retractions are equivalent at the order level. Hence old monotone
-- observers see exactly equal values. No antisymmetry on frames is needed.
module Recoding {A X : Frame l} {P Y : Frame k}
                {i : Map A X} {j : Map P Y} (e : Earlier i) (u : Earlier j)
                (f : Map P A) (g : Map Y X)
                (square : ∀ a → act g (act j a) ≡ act i (act f a)) where
  one : ∀ y → rel A (act f (act (back u) y)) (act (back e) (act g y))
  one y = greatest e (change (λ z → rel X z (act g y))
    (square (act (back u) y)) (mono g (below u y)))

  -- Reflection of order by g and surjectivity of f suffice.
  module Iso (s : Map A P) (fs : ∀ a → act f (act s a) ≡ a)
             (reflect : ∀ {a b} → rel X (act g a) (act g b) → rel Y a b) where
    other : ∀ y → rel A (act (back e) (act g y)) (act f (act (back u) y))
    other y = change (λ a → rel A a (act f (act (back u) y))) (fs b)
      (mono f (greatest u (reflect {act j (act s b)} {y} p)))
      where
      b = act (back e) (act g y)
      p : rel X (act g (act j (act s b))) (act g y)
      p rewrite square (act s b) | fs b = below e (act g y)

    observes : {C : Family A} (c : Term A C) → ∀ y →
               value c (act f (act (back u) y)) ≡ value c (act (back e) (act g y))
    observes c y = antisym (increasing c (one y)) (increasing c (other y))

-- A stricter submodel has only one standard value per code. The
-- whole owner and the varying example both satisfy this restriction.
-- Arbitrary finite dependent telescopes then cannot encode even the
-- two closed contextual programs v |-> o and v |-> v.
module Single where
  Rooted : {X : Frame l} → Family X → Set l
  Rooted {X = X} D = ∀ (x : Env X) {v} → standard (fiber D x) v → v ≡ o

  unit-root : Rooted (constant {Γ = Γ} unit)
  unit-root _ p = p

  wide-root : Rooted wide
  wide-root (extend _ o _) p = p
  wide-root (extend _ low _) p = p
  wide-root (extend _ mid _) p = p
  wide-root (extend _ red _) p = p
  wide-root (extend _ blue _) p = p
  wide-root (extend _ high _) p = p

  stable-root : (D : Family X) → Rooted D → (f : Map Γ X) → Rooted (pull D f)
  stable-root D m f y = m (act f y)

  Unique : Frame l → Set l
  Unique X = ∀ {a b} → std X a → std X b → a ≡ b

  start-here : Unique single
  start-here {tt} {tt} _ _ = refl

  more : (D : Family X) → Unique X → Rooted D → Unique (context D)
  more D one root {a} {b} p q = pair-eq a b (one (previous p) (previous q))
    (same-root (root (old a) (last p)) (root (old b) (last q)))
    where
    same-root : ∀ {v w} → v ≡ o → w ≡ o → v ≡ w
    same-root refl refl = refl

  incompatible : (T : Frame l) → Unique T → (s t : Map single T) →
                 (run : Env T → V → V) →
                 (∀ v → run (act s tt) v ≡ o) →
                 (∀ v → run (act t tt) v ≡ v) → Empty
  incompatible T unique s t run fixed varying = clash
    (fixed low) (change (λ y → run y low ≡ low)
      (sym (unique (ground s tt) (ground t tt))) (varying low))
    where
    clash : ∀ {a} → a ≡ o → a ≡ low → Empty
    clash refl ()
