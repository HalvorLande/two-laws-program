{-# OPTIONS --safe --without-K #-}

module Wall1.ChoiceTelescope where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Unit using (tt; ⊤)
open import Agda.Primitive using (Level)
open import Wall1.PointModel
open import Wall1.PointIso using (antisym)
open import Wall1.SuffixDisplay using (End; start; next; Rounded; small; pair-eq)
open Frame
open Map
open Term
open Family
open Ext
open Code
open Ordered
open Standard
open Rounded

-- The same underlying two-element suborder as SuffixDisplay.two,
-- now with BOTH endpoints standard. This is a semantic code in the
-- larger rounded menu, not an effect of having formed Unit.
flag : Code
flag = code End (λ { start → next ; next → next }) (λ _ → ⊤)
           (λ { start start → refl ; next next → refl })

accepted : Rounded flag
cut accepted = cut small
inside accepted = inside small
lower-bound accepted = lower-bound small
greatest-below accepted = greatest-below small

H = context (constant {Γ = Line} flag)
Tag = Env H

off on-tag : V → Tag
off a = extend (test a) o start
on-tag a = extend (test a) mid next

stored fresh : Map Line H
act stored x = off (new x)
mono stored p = both (both tt (entry p)) same
ground stored p = ready (ready tt (last p)) tt
act fresh x = on-tag o
mono fresh _ = ident H
ground fresh _ = ready (ready tt refl) tt

private
  variable a b v w : V

  top : ∀ v → v ≤ high
  top o = least
  top low = lower (left ltop)
  top mid = left ltop
  top red = ltop
  top blue = rtop
  top high = same

  absurd : {X : Set} → Empty → X
  absurd ()

  sym : ∀ {X : Set} {x y : X} → x ≡ y → y ≡ x
  sym refl = refl

  infixr 3 _∙_
  _∙_ : ∀ {k} {X : Set k} {x y z : X} → x ≡ y → y ≡ z → x ≡ z
  refl ∙ q = q

open import Wall1.ChoiceShape as Shape
  using (Program; hold; ask; _⊑_; fixed; bottom; self; sound; complete; Exact)
  renaming (top to maximum)

-- Every generalized tag has one of the seven old value-level actions.
-- At the generic tag, however, there is no globally fixed branch.
switch : V → Program
switch o = ask
switch _ = hold high

label : Tag → Program
label (extend x _ start) = hold (new x)
label (extend x _ next) = switch (new x)

select : Tag → V → V
select t v = Shape.run (label t) v

private
  switches : a ≤ b → switch a ⊑ switch b
  switches {o} {o} _ = self
  switches {o} {low} _ = maximum
  switches {o} {mid} _ = maximum
  switches {o} {red} _ = maximum
  switches {o} {blue} _ = maximum
  switches {o} {high} _ = maximum
  switches {low} same = fixed same
  switches {low} (lower same) = fixed same
  switches {low} (lower (left same)) = fixed same
  switches {low} (lower (right same)) = fixed same
  switches {low} (lower (left ltop)) = fixed same
  switches {low} (lower (right rtop)) = fixed same
  switches {mid} p with p
  ... | same = fixed same
  ... | left same = fixed same
  ... | right same = fixed same
  ... | left ltop = fixed same
  ... | right rtop = fixed same
  switches {red} same = fixed same
  switches {red} ltop = fixed same
  switches {blue} same = fixed same
  switches {blue} rtop = fixed same
  switches {high} same = fixed same

  jump : a ≤ b → hold a ⊑ switch b
  jump {a} {o} p with antisym p least
  ... | refl = bottom
  jump {a} {low} p = fixed (top a)
  jump {a} {mid} p = fixed (top a)
  jump {a} {red} p = fixed (top a)
  jump {a} {blue} p = fixed (top a)
  jump {a} {high} p = fixed (top a)

  argument : ∀ s → v ≤ w → Shape.run s v ≤ Shape.run s w
  argument (hold _) p = same
  argument ask p = p

increasing-label : ∀ {x y} → rel H x y → label x ⊑ label y
increasing-label {extend _ _ start} {extend _ _ start} p = fixed (entry (base p))
increasing-label {extend _ _ start} {extend _ _ next} p = jump (entry (base p))
increasing-label {extend _ _ next} {extend _ _ start} (both _ (left ()))
increasing-label {extend _ _ next} {extend _ _ start} (both _ (right ()))
increasing-label {extend _ _ next} {extend _ _ next} p = switches (entry (base p))

eval : Term (U H) (constant unit)
value eval x = select (old x) (new x)
member eval _ = tt
increasing eval {x} {y} p = chain (sound (increasing-label (base p)) (new x))
  (argument (label (old y)) (entry p))
canonical eval {extend (extend (extend tt a tt) _ start) v tt} p = last (previous (previous p))
canonical eval {extend (extend (extend tt a tt) _ next) v tt} p
  rewrite last (previous (previous p)) = last p

stored-law : ∀ x v → select (act stored x) v ≡ new x
stored-law _ _ = refl

fresh-law : ∀ x v → select (act fresh x) v ≡ v
fresh-law _ _ = refl

-- The real choice of representation first appears at a nonpoint
-- stored input with the switch on. If no new individual actions are
-- admitted there, monotonicity forces exactly the top constant.
module Forced (pick : Tag → Program)
              (monotone : ∀ {s t} → rel H s t → pick s ⊑ pick t)
              (store : ∀ a → pick (off a) ≡ hold a)
              (future : pick (on-tag o) ≡ ask) where
  forced : ∀ a → (a ≡ o → Empty) → pick (on-tag a) ≡ hold high
  forced a ne = only (pick (on-tag a)) p q
    where
    p : hold a ⊑ pick (on-tag a)
    p = change (_⊑ pick (on-tag a)) (store a)
      (monotone {off a} {on-tag a} (both (both tt same) least))
    q : ask ⊑ pick (on-tag a)
    q = change (_⊑ pick (on-tag a)) future
      (monotone {on-tag o} {on-tag a} (both (both tt least) same))
    only : ∀ t → hold a ⊑ t → ask ⊑ t → t ≡ hold high
    only _ _ maximum = refl
    only _ bottom self = absurd (ne refl)

-- Canonical representatives have an exact section at the level of
-- orders. Move every tag for the high constant to (high,on).
repr : Program → Tag
repr ask = on-tag o
repr (hold high) = on-tag high
repr (hold a) = off a

exact : ∀ p → label (repr p) ≡ p
exact ask = refl
exact (hold o) = refl
exact (hold low) = refl
exact (hold mid) = refl
exact (hold red) = refl
exact (hold blue) = refl
exact (hold high) = refl

private
  to-repr : a ≤ b → rel H (off a) (repr (hold b))
  to-repr {a} {o} p = both (both tt p) same
  to-repr {a} {low} p = both (both tt p) same
  to-repr {a} {mid} p = both (both tt p) same
  to-repr {a} {red} p = both (both tt p) same
  to-repr {a} {blue} p = both (both tt p) same
  to-repr {a} {high} p = both (both tt p) least

respect : ∀ {s t} → s ⊑ t → rel H (repr s) (repr t)
respect (fixed {o} p) = to-repr p
respect (fixed {low} p) = to-repr p
respect (fixed {mid} p) = to-repr p
respect (fixed {red} p) = to-repr p
respect (fixed {blue} p) = to-repr p
respect (fixed {high} same) = ident H
respect bottom = both (both tt same) least
respect self = ident H
respect maximum = both (both tt least) same

normal : Map H H
act normal t = repr (label t)
mono normal p = respect (increasing-label p)
ground normal {extend (extend tt a tt) _ start} p rewrite last (previous p) =
  ready (ready tt refl) tt
ground normal {extend (extend tt a tt) _ next} p rewrite last (previous p) =
  ready (ready tt refl) tt

preserves : ∀ x v → select (act normal x) v ≡ select x v
preserves x v = cong (λ f → Shape.run f v) (exact (label x))

idempotent : ∀ x → act normal (act normal x) ≡ act normal x
idempotent x = cong repr (exact (label x))

separates : ∀ p q → (∀ v → Shape.run p v ≡ Shape.run q v) → p ≡ q
separates (hold a) (hold b) e = cong hold (e o)
separates ask ask e = refl
separates (hold a) ask e with sym (e o) ∙ e low
... | ()
separates ask (hold a) e with e o ∙ sym (e low)
... | ()

merges : ∀ x y → (∀ v → select x v ≡ select y v) → act normal x ≡ act normal y
merges x y e = cong repr (separates (label x) (label y) e)

-- Responses made available at X are exactly select after a legal
-- preparation X → H. A representing T must encode select itself at
-- H. Its own generic answer at T must be in the scope. Uniqueness
-- is needed only at these two parameter contexts.
open import Wall1.SuffixDisplay using (Menu)

module Universal {l : Level} (T : Frame l)
                 (use : Env T → V → V)
                 (prepare : Map H T)
                 (beta-law : ∀ x v → use (act prepare x) v ≡ select x v)
                 (generic : Map T H)
                 (in-scope : ∀ t v → select (act generic t) v ≡ use t v)
                 (unique-H : (f g : Map H T) →
                   (∀ x v → use (act f x) v ≡ use (act g x) v) →
                   ∀ x → act f x ≡ act g x)
                 (unique-T : (f g : Map T T) →
                   (∀ t v → use (act f t) v ≡ use (act g t) v) →
                   ∀ t → act f t ≡ act g t) where
  class : Env T → Program
  class t = label (act generic t)

  back : Program → Env T
  back p = act prepare (repr p)

  covers : ∀ p → class (back p) ≡ p
  covers p = separates (class (back p)) p (λ v →
    in-scope (back p) v ∙ beta-law (repr p) v ∙ cong (λ d → Shape.run d v) (exact p))

  canonical-tag : ∀ x → act prepare (act normal x) ≡ act prepare x
  canonical-tag = unique-H (prepare ∘ normal) prepare
    (λ x v → beta-law (act normal x) v ∙ preserves x v ∙ sym (beta-law x v))

  round : ∀ t → back (class t) ≡ t
  round t = canonical-tag (act generic t) ∙ unique-T (prepare ∘ generic) identity
    (λ y v → beta-law (act generic y) v ∙ in-scope y v) t

  shape : Exact T
  Exact.label shape = class
  Exact.name shape = back
  Exact.covers shape = covers
  Exact.forward shape x y p = increasing-label (mono generic p)
  Exact.reflect shape x y h =
    change (rel T x) (round y) (change (λ u → rel T u (back (class y))) (round x)
      (mono prepare (respect h)))

-- In particular the normalized subset is a retract at the level of
-- frames but cannot split through any of these eligible telescopes.
no-empty : Exact single → Empty
no-empty = Shape.empty

no-display : ∀ {l} {X : Frame l} (D : Family X) → Menu D → Exact (context D) → Empty
no-display = Shape.Last.impossible-shape

-- The image of the normalization is available as an ambient frame.
-- This is the exact object that is missing from the allowed telescopes.
-- A program is standard when its canonical preparation is standard.
Image : Frame Agda.Primitive.lzero
Env Image = Program
rel Image = _⊑_
std Image p = std H (repr p)
ident Image {x} = complete x x (λ _ → same)
compose Image {x} {y} {z} p q = complete x z (λ a → chain (sound p a) (sound q a))

encode : Map H Image
act encode = label
mono encode = increasing-label
ground encode = ground normal

decode : Map Image H
act decode = repr
mono decode = respect
ground decode p = p

split : ∀ p → act encode (act decode p) ≡ p
split = exact

application : Term (U Image) (constant unit)
value application x = Shape.run (old x) (new x)
member application _ = tt
increasing application {x} {y} p =
  chain (sound (base p) (new x)) (argument (old y) (entry p))
canonical application {x} p = change (λ s → Shape.run s (new x) ≡ o) (exact (old x))
  (canonical eval {embed H (repr (old x)) (new x)} (ready (previous p) (last p)))

module Behavior {k : Level} (X : Frame k) where
  -- A response here is initially supplied by a preparation. Equal
  -- actions at all arguments must receive equal codes, pointwise.
  pack : Map X H → Map X Image
  pack f = encode ∘ f

  beta-code : ∀ (f : Map X H) x v →
              Shape.run (act (pack f) x) v ≡ select (act f x) v
  beta-code f x v = refl

  covers : (g : Map X Image) → ∀ x v →
           select (act (decode ∘ g) x) v ≡ Shape.run (act g x) v
  covers g x v = cong (λ p → Shape.run p v) (exact (act g x))

  unique : ∀ (f g : Map X Image) →
           (∀ x v → Shape.run (act f x) v ≡ Shape.run (act g x) v) →
           ∀ x → act f x ≡ act g x
  unique f g eq x = separates (act f x) (act g x) (eq x)

  stable : ∀ {j} {Y : Frame j} (f : Map X H) (σ : Map Y X) y →
           act (encode ∘ (f ∘ σ)) y ≡ act (pack f ∘ σ) y
  stable f σ y = refl

-- Isomorphism control. Swapping red and blue preserves the whole
-- experiment, but the swap function itself is outside the seven actions.
open import Wall1.PointIso using (module Exchange)
open Exchange using (swap; ordered)

recode : Program → Program
recode (hold a) = hold (swap a)
recode ask = ask

equivariant : ∀ p v → Shape.run (recode p) (swap v) ≡ swap (Shape.run p v)
equivariant (hold a) v = refl
equivariant ask v = refl

swapped : Term Line (constant unit)
value swapped x = swap (new x)
member swapped x = tt
increasing swapped p = ordered (entry p)
canonical swapped {x} p rewrite last p = refl

omitted : (p : Program) → (∀ v → Shape.run p v ≡ value swapped (test v)) → Empty
omitted (hold a) h with sym (h o) ∙ h low
... | ()
omitted ask h with h red
... | ()
