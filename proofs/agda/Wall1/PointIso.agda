{-# OPTIONS --safe --without-K #-}

module Wall1.PointIso where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Unit using (⊤; tt)
open import Wall1.PointModel
  using (V; o; low; mid; red; blue; high; _≤_; same; least; lower; left; right;
         ltop; rtop; Code; _⊆_; incl; unit; Empty; raise; run; stays)
open Code
open _⊆_

private
  variable
    A B A₀ A₁ B₀ B₁ : Code
    x y : V

  cong : {X Y : Set} (f : X → Y) {x y : X} → x ≡ y → f x ≡ f y
  cong f refl = refl

  sym : {X : Set} {x y : X} → x ≡ y → y ≡ x
  sym refl = refl

  infixr 3 _∙_
  _∙_ : {X : Set} {x y z : X} → x ≡ y → y ≡ z → x ≡ z
  refl ∙ q = q

  change : ∀ {v w u t} → v ≡ w → u ≡ t → v ≤ u → w ≤ t
  change refl refl p = p

antisym : x ≤ y → y ≤ x → x ≡ y
antisym same q = refl
antisym p same = refl
antisym least least = refl
antisym least (lower (left ()))
antisym least (lower (right ()))
antisym least (left ())
antisym least (right ())
antisym (lower (left ())) least
antisym (lower (right ())) least
antisym (lower (left ())) (lower q)
antisym (lower (right ())) (lower q)

-- At any fixed old environment compare the two slices at the point
-- and at a later index. The only assumption between slices is order
-- preservation, not equality after restricting to the old fiber.
record Arrow (A B : Code) : Set where
  constructor arrow
  field
    send : ∀ {v} → has A v → V
    lands : ∀ {v} (p : has A v) → has B (send p)
    mono : ∀ {v w} (p : has A v) (q : has A w) → v ≤ w → send p ≤ send q
open Arrow

record Across (i : A₀ ⊆ A₁) (j : B₀ ⊆ B₁) : Set where
  constructor across
  field
    start : Arrow A₀ B₀
    end : Arrow A₁ B₁
    later : ∀ {v w} (p : has A₀ v) (q : has A₁ w) → v ≤ w → send start p ≤ send end q
open Across

record Iso (i : A₀ ⊆ A₁) (j : B₀ ⊆ B₁) : Set where
  constructor iso
  field
    f : Across i j
    g : Across j i
    gf₀ : ∀ {v} (p : has A₀ v) → send (start g) (lands (start f) p) ≡ v
    fg₀ : ∀ {v} (p : has B₀ v) → send (start f) (lands (start g) p) ≡ v
    gf₁ : ∀ {v} (p : has A₁ v) → send (end g) (lands (end f) p) ≡ v
    fg₁ : ∀ {v} (p : has B₁ v) → send (end f) (lands (end g) p) ≡ v
open Iso

-- Inclusion of the old answer commutes with all these isomorphisms.
-- Even the standardness restriction on recodings is unnecessary.
plain-square : {i : A₀ ⊆ A₁} {j : B₀ ⊆ B₁}
               (e : Iso i j) (p : has A₀ x) →
               send (end (f e)) (up i p) ≡ send (start (f e)) p
plain-square {i = i} {j = j} e p = antisym reverse (later (f e) p (up i p) same)
  where
  z = lands (start (f e)) p
  z′ = up j z
  step = change (gf₀ e p) refl (later (g e) z z′ same)
  reverse = change refl (fg₁ e z′) (mono (end (f e)) (up i p) (lands (end (g e)) z′) step)

-- The noncanonical rule calls raise at every nonpoint. A recoding
-- which respects the extra operation also preserves this response.
Respects : Arrow A B → Set
Respects {A} h = ∀ {v} (p : has A v) → send h (closed A p) ≡ raise (send h p)

module Raised {i : A₀ ⊆ A₁} {j : B₀ ⊆ B₁} (e : Iso i j)
              (h : Respects (start (f e))) where
  private
    commute : ∀ {v} (p : has A₀ v) (z : V) →
              send (start (f e)) (stays A₀ p z) ≡ run (send (start (f e)) p) z
    commute p o = refl
    commute p low = h p
    commute p mid = h p
    commute p red = h p
    commute p blue = h p
    commute p high = h p

  square : ∀ {v} (p : has A₀ v) (z : V) →
           send (end (f e)) (stays A₁ (up i p) z) ≡ run (send (start (f e)) p) z
  square p z = cong (send (end (f e))) (thin A₁ _ _) ∙
               plain-square e (stays A₀ p z) ∙ commute p z

stay : A ⊆ A
stay = incl (λ p → p)

-- Automorphisms of the whole Unit poset fix o, low and mid
-- and send everything above mid to a value above mid.
act : Arrow unit unit → V → V
act d v = send d {v} tt

increasing : (d : Arrow unit unit) → ∀ {v w} → v ≤ w → act d v ≤ act d w
increasing d {v} {w} h = mono d {v} {w} tt tt h

private
  record Auto (d t : Arrow unit unit) : Set where
    constructor inverse
    field
      td : ∀ v → act t (act d v) ≡ v
      dt : ∀ v → act d (act t v) ≡ v
  open Auto

  nonzero-low : (v : V) → (v ≡ o → Empty) → low ≤ v
  nonzero-low o h with h refl
  ... | ()
  nonzero-low low _ = same
  nonzero-low mid _ = lower same
  nonzero-low red _ = lower (left same)
  nonzero-low blue _ = lower (right same)
  nonzero-low high _ = lower (left ltop)

  beyond : (v : V) → (v ≡ o → Empty) → (v ≡ low → Empty) → mid ≤ v
  beyond o h k with h refl
  ... | ()
  beyond low h k with k refl
  ... | ()
  beyond mid _ _ = same
  beyond red _ _ = left same
  beyond blue _ _ = right same
  beyond high _ _ = left ltop

  switched : ∀ {d t} → Auto d t → Auto t d
  switched a = inverse (dt a) (td a)

  fixes-o : ∀ {d t} → Auto d t → act d o ≡ o
  fixes-o {d} {t} a = antisym
    (change refl (dt a o) (increasing d {o} {act t o} least)) least

  above-o : ∀ {d t} → Auto d t → low ≤ act d low
  above-o {d} {t} a = nonzero-low _ λ e →
    bad (sym (td a low) ∙ cong (act t) e ∙ fixes-o (switched a))
    where
    bad : low ≡ o → Empty
    bad ()

  fixes-low : ∀ {d t} → Auto d t → act d low ≡ low
  fixes-low {d} {t} a = antisym
    (change refl (dt a low) (increasing d (above-o (switched a)))) (above-o a)

  above-low : ∀ {d t} → Auto d t → mid ≤ act d mid
  above-low {d} {t} a = beyond _
    (λ e → bad₀ (sym (td a mid) ∙ cong (act t) e ∙ fixes-o (switched a)))
    (λ e → bad₁ (sym (td a mid) ∙ cong (act t) e ∙ fixes-low (switched a)))
    where
    bad₀ : mid ≡ o → Empty
    bad₀ ()
    bad₁ : mid ≡ low → Empty
    bad₁ ()

  fixes-mid : ∀ {d t} → Auto d t → act d mid ≡ mid
  fixes-mid {d} {t} a = antisym
    (change refl (dt a mid) (increasing d (above-low (switched a)))) (above-low a)

  raised-fixed : ∀ {v} → mid ≤ v → raise v ≡ v
  raised-fixed same = refl
  raised-fixed (left same) = refl
  raised-fixed (left ltop) = refl
  raised-fixed (right same) = refl
  raised-fixed (right rtop) = refl

  commute-all : ∀ {d t} → Auto d t → ∀ v → act d (raise v) ≡ raise (act d v)
  commute-all a o rewrite fixes-o a = fixes-mid a
  commute-all a low rewrite fixes-low a = fixes-mid a
  commute-all a mid rewrite fixes-mid a = refl
  commute-all {d} a red = sym (raised-fixed (change (fixes-mid a) refl (increasing d (left same))))
  commute-all {d} a blue = sym (raised-fixed (change (fixes-mid a) refl (increasing d (right same))))
  commute-all {d} a high = sym (raised-fixed (change (fixes-mid a) refl (increasing d (left ltop))))

module Whole (e : Iso (stay {unit}) (stay {unit})) where
  respects : Respects (start (f e))
  respects {v} tt = commute-all {start (f e)} {start (g e)}
    (inverse (λ v → gf₀ e {v} tt) (λ v → fg₀ e {v} tt)) v

  open Raised e respects public using (square)

-- Pointed standardness and monotonicity need not force compatibility
-- with raise on proper subcodes. Here both first elements are standard.
module Proper where
  data L : V → Set where
    a : L o
    b : L mid

  data R : V → Set where
    c : R mid
    d : R high

  S T : Code
  has S = L
  closed S a = b
  closed S b = b
  standard S v = v ≡ o
  thin S a a = refl
  thin S b b = refl
  has T = R
  closed T c = c
  closed T d = d
  standard T v = v ≡ mid
  thin T c c = refl
  thin T d d = refl

  out : Arrow S T
  send out a = mid
  send out b = high
  lands out a = c
  lands out b = d
  mono out a a _ = same
  mono out a b _ = left ltop
  mono out b a (left ())
  mono out b a (right ())
  mono out b b _ = same

  back : Arrow T S
  send back c = o
  send back d = mid
  lands back c = a
  lands back d = b
  mono back c c _ = same
  mono back c d _ = least
  mono back d c ()
  mono back d d _ = same

  shift : Iso (stay {S}) (stay {T})
  f shift = across out out (mono out)
  g shift = across back back (mono back)
  gf₀ shift a = refl
  gf₀ shift b = refl
  gf₁ shift a = refl
  gf₁ shift b = refl
  fg₀ shift c = refl
  fg₀ shift d = refl
  fg₁ shift c = refl
  fg₁ shift d = refl

  incompatible : Respects out → Empty
  incompatible h with h a
  ... | ()

  fails : send out (stays S a low) ≡ run (send out a) low → Empty
  fails ()

-- Noninvertible contextual maps on Unit need no object-level
-- abstraction. At each of the two slices discard the old input.
ignore : V → Arrow unit unit
ignore v = arrow (λ _ → v) (λ _ → tt) (λ _ _ _ → same)

discard : (z : V) → Across (stay {unit}) (stay {unit})
discard z = across (ignore o) (ignore z) (λ _ _ _ → least)

-- The two maps use the same starting value. At a fixed later index,
-- commutation with both would determine the very same output twice.
fusion : (answer : V) (z : V) → Set
fusion answer z = act (end (discard z)) answer ≡ answer

force-point : ∀ {v z} → fusion v o → fusion v z → o ≡ z
force-point p q = p ∙ sym q

plain-fails : fusion o low → Empty
plain-fails ()

-- An alternative positive criterion for tests by invertible maps.
-- Each admissible symmetry of the source fixing a seed must fix the
-- value transported from it. A decoder that recovers the point from
-- this simultaneous fixedness suffices for a contraction.
module Detect {Owner Payload Tests : Set}
              (point : Owner) (seed : Payload)
              (action : Tests → Owner → Payload → Payload)
              (fix : ∀ i → action i point seed ≡ seed) where
  Detects : Set
  Detects = (x : Owner) (v : Payload) → ((i : Tests) → action i x v ≡ v) → point ≡ x

  consequence : (E : Payload → Owner → Payload) →
    (∀ i x → action i x (E seed x) ≡ E (action i point seed) x) →
    Detects → (x : Owner) → point ≡ x
  consequence E natural detects x = detects x (E seed x)
    (λ i → natural i x ∙ cong (λ z → E z x) (fix i))

-- Restrict the admissible fibers. The whole Unit poset and any
-- subcode supported within the upper three values are allowed.
data Upper : V → Set where
  first-color : Upper red
  second-color : Upper blue
  ceiling : Upper high

data Allowed : Code → Set₁ where
  whole : Allowed unit
  upper : ∀ {A} → (∀ {v} → has A v → Upper v) → Allowed A

private
  trivial : Upper x → raise x ≡ x
  trivial first-color = refl
  trivial second-color = refl
  trivial ceiling = refl

  ascend : Upper x → x ≤ y → (x ≡ y → Empty) → y ≡ high
  ascend _ same ne with ne refl
  ... | ()
  ascend first-color ltop _ = refl
  ascend second-color rtop _ = refl

  no-chain : ∀ {x y z} → Upper x → x ≤ y → y ≤ z →
             (x ≡ y → Empty) → (y ≡ z → Empty) → Empty
  no-chain u p q ne nf with ascend u p ne
  ... | refl with q
  ...   | same = nf refl

  agrees : (d : Arrow A B) {v w : V} (p : has A v) (q : has A w) →
           v ≡ w → send d p ≡ send d q
  agrees {A} d p q refl = cong (send d) (thin A p q)

  apart : (d : Arrow A B) (t : Arrow B A)
          (eq : ∀ {v} (p : has A v) → send t (lands d p) ≡ v)
          {v w : V} (p : has A v) (q : has A w) →
          send d p ≡ send d q → v ≡ w
  apart d t eq p q e = sym (eq p) ∙ agrees t (lands d p) (lands d q) e ∙ eq q

  too-short : (u : ∀ {v} → has B v → Upper v) →
              (d : Arrow unit B) (t : Arrow B unit) →
              (∀ {v} (p : has unit v) → send t (lands d {v} p) ≡ v) → Empty
  too-short u d t eq = no-chain (u (lands d {o} tt))
    (mono d {o} {low} tt tt least) (mono d {low} {mid} tt tt (lower same))
    (λ e → diff₁ (apart d t eq {o} {low} tt tt e))
    (λ e → diff₂ (apart d t eq {low} {mid} tt tt e))
    where
    diff₁ : o ≡ low → Empty
    diff₁ ()
    diff₂ : low ≡ mid → Empty
    diff₂ ()

  upper-respects : (u : ∀ {v} → has A v → Upper v) →
                   (w : ∀ {v} → has B v → Upper v) →
                   (d : Arrow A B) → Respects d
  upper-respects {A} u w d p = agrees d (closed A p) p (trivial (u p)) ∙
                                sym (trivial (w (lands d p)))

compatible : {i : A₀ ⊆ A₁} {j : B₀ ⊆ B₁}
             (a : Allowed A₀) (b : Allowed B₀) (e : Iso i j) → Respects (start (f e))
compatible whole whole e {v} tt = commute-all {start (f e)} {start (g e)}
  (inverse (λ v → gf₀ e {v} tt) (λ v → fg₀ e {v} tt)) v
compatible whole (upper w) e with too-short w (start (f e)) (start (g e)) (gf₀ e)
... | ()
compatible (upper u) whole e with too-short u (start (g e)) (start (f e)) (fg₀ e)
... | ()
compatible (upper u) (upper w) e = upper-respects u w (start (f e))

module Restricted {i : A₀ ⊆ A₁} {j : B₀ ⊆ B₁}
                  (a : Allowed A₀) (b : Allowed B₀) (e : Iso i j) where
  open Raised e (compatible a b e) public using (square)

-- The isomorphism test has a nonidentity example even on Unit.
module Exchange where
  swap : V → V
  swap red = blue
  swap blue = red
  swap t = t

  twice : ∀ t → swap (swap t) ≡ t
  twice o = refl
  twice low = refl
  twice mid = refl
  twice red = refl
  twice blue = refl
  twice high = refl

  ordered : x ≤ y → swap x ≤ swap y
  ordered same = same
  ordered least = least
  ordered (lower p) = lower (ordered p)
  ordered (left p) = right (ordered p)
  ordered (right p) = left (ordered p)
  ordered ltop = rtop
  ordered rtop = ltop

  transposition : Arrow unit unit
  send transposition {v} p = swap v
  lands transposition p = tt
  mono transposition p q e = ordered e

  both : Across (stay {unit}) (stay {unit})
  both = across transposition transposition (mono transposition)

  exchange : Iso (stay {unit}) (stay {unit})
  exchange = iso both both (λ {v} _ → twice v) (λ {v} _ → twice v)
                           (λ {v} _ → twice v) (λ {v} _ → twice v)

  moved : act transposition red ≡ red → Empty
  moved ()

  included = Restricted.square whole whole exchange

-- If a cancellable translation action is independently available,
-- its sole test suffices. Nothing here supplies such an operation.
module Translation {G : Set} (point : G) (mul : G → G → G)
                   (neutral : ∀ v → mul point v ≡ v)
                   (cancel : ∀ x y v → mul x v ≡ mul y v → x ≡ y) where
  module D = Detect {Tests = ⊤} point point (λ _ → mul) (λ _ → neutral point)
  detects : D.Detects
  detects x v fixes = cancel point x v (neutral v ∙ sym (fixes tt))

  collapse : (E : G → G → G) →
    (∀ x → mul x (E point x) ≡ E (mul point point) x) → ∀ x → point ≡ x
  collapse E commutes = D.consequence E (λ _ → commutes) detects
