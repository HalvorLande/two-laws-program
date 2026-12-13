{-# OPTIONS --safe --without-K #-}

module Wall1.PointTests where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Unit using (tt)
open import Agda.Primitive using (Level; _⊔_; lzero; lsuc)
open import Wall1.PointModel
open Frame
open Map
open Term
open Code
open Ext
open Family
open import Wall1.PointIso
  using (Allowed; Upper; first-color; second-color; ceiling; whole; upper)
import Wall1.PointSyntax as S

-- The narrower model admits the whole owner or any subcode supported
-- on red, blue and high. The image of the eliminator remains in the
-- prescribed fiber. No choice of a distinguished representative of
-- an isomorphism class of environments is needed.
private
  variable
    l k : Level
    Γ : Frame l
    Δ : Frame k

Legal : {X : Frame l} → Family X → Set (l ⊔ lsuc lzero)
Legal {X = Γ} A = (g : Env Γ) → Allowed (fiber A g)

rename : {A : Family Γ} → Legal A → (σ : Map Δ Γ) → Legal (pull A σ)
rename p σ d = p (act σ d)

open-legal : {A : Family (U Γ)} → Legal A →
             (z : Term Γ (constant unit)) → Legal (open-at A z)
open-legal p z g = p (embed _ g (value z g))

empty-code : Allowed none
empty-code = upper (λ ())

single-code : Allowed singleton
single-code = upper (λ { present → first-color })

on-ok : (v : V) → Allowed (on v)
on-ok o = empty-code
on-ok low = single-code
on-ok mid = single-code
on-ok red = single-code
on-ok blue = single-code
on-ok high = single-code

mid-ok : (v : V) → Allowed (middle v)
mid-ok o = empty-code
mid-ok low = empty-code
mid-ok mid = single-code
mid-ok red = single-code
mid-ok blue = single-code
mid-ok high = single-code

threshold-ok : (v : V) → Allowed (threshold v)
threshold-ok o = empty-code
threshold-ok low = empty-code
threshold-ok mid = empty-code
threshold-ok red = single-code
threshold-ok blue = single-code
threshold-ok high = single-code

palette-ok : Legal Seed.A
palette-ok g = upper pr
  where
  pr : ∀ {v} → Seed.colors (new g) v → Upper v
  pr {o} ()
  pr {low} ()
  pr {mid} ()
  pr {red} _ = first-color
  pr {blue} _ = second-color
  pr {high} _ = ceiling

-- Confirm the failed transfers in exactly the isomorphism-invariant
-- scope, without relying on the counterexample on arbitrary subcodes.
Move : Term Line (constant unit) → Term Line (constant unit) → Set₁
Move s t = (A : Family Line) → Legal A →
           Term (context (pull A (index s))) (pull (pull A (index t)) forget)

forward : (z : Term Line (constant unit)) → Move at0 z
forward z A ok = term (value out) (member out) (increasing out) (canonical out)
  where
  source = pull A (index at0)
  family = pull A (lift (drop ∘ forget {A = source}))
  out = elim family (variable-at source) (reindex z forget)

backward : Move var at0 → Empty
backward f = member (f late (λ g → on-ok (new g))) (extend (test low) red present)

backward-h : Move h at0 → Empty
backward-h f = member (f late (λ g → on-ok (new g))) (extend (test low) red present)

vary-to-h : Move var h → Empty
vary-to-h f = member (f higher (λ g → threshold-ok (new g))) (extend (test red) red present)

h-to-vary : Move h var → Empty
h-to-vary f = member (f middle-family (λ g → mid-ok (new g))) (extend (test low) red present)

-- At standard inputs even dependent continuations see identical
-- extended environments. A late client may observe any function of
-- that environment. Inspection of the syntax is not an observation
-- of the environment.
module StandardUse (x y : Term Γ (constant unit)) where
  at-point : (g : Env Γ) → std Γ g → act (section x) g ≡ act (section y) g
  at-point g st = cong (embed _ g) (meet (point-good x st) (point-good y st))
    where
    meet : ∀ {i j : V} → i ≡ o → j ≡ o → i ≡ j
    meet refl refl = refl

  closed-observations : {Z : Set k} (read : Env (U Γ) → Z) (g : Env Γ) → std Γ g →
    read (act (section x) g) ≡ read (act (section y) g)
  closed-observations read g st = cong read (at-point g st)

  -- The transported output is the very same value, in the new fiber.
  dependent : (A : Family (U Γ)) (t : Term (U Γ) A) (g : Env Γ) → std Γ g →
    has (fiber A (act (section y) g)) (value t (act (section x) g))
  dependent A t g st = change (λ e → has (fiber A e) (value t (act (section x) g)))
    (at-point g st) (member t (act (section x) g))

-- A separate model. Small arrows give movement in both directions,
-- with beta at the point, but still need not give open equality,
-- invertibility, or coherent path transport.
module Arrows where
  open S.Display
    renaming (Code to Box; Family to Motive; U to Index; constant to constant-operation)

  arrow : Box → Box → Box
  arrow A B = marked (El A → El B) (λ _ → at-i B) (λ _ → at-j B)

  back : (P : Motive) (z : Index) → El (P z) → El (P star)
  back P = fill (λ t → arrow (P t) (P star)) (λ d → d)

  beta-back : (P : Motive) (d : El (P star)) → back P star d ≡ d
  beta-back P d = refl

  move : (P : Motive) (z w : Index) → El (P z) → El (P w)
  move P z w d = fill P (back P z d) w

  beta-move : (P : Motive) (d : El (P star)) → move P star star d ≡ d
  beta-move P d = refl

  D : Motive
  D _ = owner neither

  fixed-fails : fill D star i ≡ star → Empty
  fixed-fails ()

  varying-fails : fill D star i ≡ i → Empty
  varying-fails ()

  round-trip-fails : back D i (fill D star i) ≡ star → Empty
  round-trip-fails ()

  self-fails : move D i i star ≡ star → Empty
  self-fails ()

-- Exactly when can a recipient return arbitrary late data to the
-- initial fiber, fixing every value already supplied at the point?
-- At the last stage one needs a monotone map to the base that is
-- above each old input. It need not be equal to it at that stage.
module Return (D : Family Line) where
  open import Wall1.PointIso using (Arrow)
  open Arrow
  open Ordered
  open Standard
  open _⊆_

  F : V → Code
  F x = fiber D (test x)

  inc : ∀ {x y} → x ≤ y → F x ⊆ F y
  inc {x} {y} p = along D {test x} {test y} (both tt p)

  final : (x : V) → x ≤ high
  final o = least
  final low = lower (left ltop)
  final mid = left ltop
  final red = ltop
  final blue = rtop
  final high = same

  include : ∀ {x v} → has (F x) v → has (F high) v
  include {x} p = up (inc (final x)) p

  Data = context D
  Back = Term Data (constant (F o))

  at : ∀ {x v} → has (F x) v → Env Data
  at {x} {v} p = extend (test x) v p

  Law : Back → Set
  Law f = ∀ {v} (p : has (F o) v) → value f (at {o} p) ≡ v

  record End : Set where
    field
      last-map : Arrow (F high) (F o)
      above : ∀ {v} (p : has (F o) v) → v ≤ send last-map (include {o} p)
  open End

  extract : (f : Back) → Law f → End
  send (last-map (extract f law)) p = value f (at {high} p)
  lands (last-map (extract f law)) p = member f (at {high} p)
  mono (last-map (extract f law)) p q e = increasing f {at {high} p} {at {high} q}
    (both (both tt same) e)
  above (extract f law) p = change (_≤ value f (at {high} (include {o} p))) (law p)
    (increasing f {at {o} p} {at {high} (include {o} p)} (both (both tt least) same))

  module Build (e : End) where
    u = last-map e

    get : (x v : V) → has (F x) v → V
    get o v p = v
    get x v p = send u (include {x} p)

    before : ∀ {x v} (p : has (F x) v) → x ≡ o → get x v p ≡ v
    before p refl = refl

    later : ∀ {x v} (p : has (F x) v) → (x ≡ o → Empty) →
            get x v p ≡ send u (include {x} p)
    later {o} p no with no refl
    ... | ()
    later {low} p _ = refl
    later {mid} p _ = refl
    later {red} p _ = refl
    later {blue} p _ = refl
    later {high} p _ = refl

    data Slice (x : V) : Set where
      initial : x ≡ o → Slice x
      future : (x ≡ o → Empty) → Slice x

    classify : (x : V) → Slice x
    classify o = initial refl
    classify low = future (λ ())
    classify mid = future (λ ())
    classify red = future (λ ())
    classify blue = future (λ ())
    classify high = future (λ ())

    ok : ∀ x v (p : has (F x) v) → has (F o) (get x v p)
    ok x v p with classify x
    ... | initial refl = p
    ... | future no rewrite later {x} p no = lands u (include {x} p)

    order : ∀ {x y v w} (p : has (F x) v) (q : has (F y) w) →
      x ≤ y → v ≤ w → get x v p ≤ get y w q
    order {x} {y} p q le vw with classify x
    ... | future no rewrite later {x} p no | later {y} q (nonpoint le no) =
      mono u (include {x} p) (include {y} q) vw
    ... | initial refl with classify y
    ...   | initial refl = vw
    ...   | future ny rewrite later {y} q ny =
      chain (above e p) (mono u (include {o} p) (include {y} q) vw)

    reader : Back
    value reader g = get (new (old g)) (new g) (valid g)
    member reader g = ok (new (old g)) (new g) (valid g)
    increasing reader {g} {h} r = order {new (old g)} {new (old h)}
      (valid g) (valid h) (entry (base r)) (entry r)
    canonical reader {extend (extend tt x tt) v p} s with last (previous s)
    ... | refl = last s

    computes : Law reader
    computes p = refl

-- A single dependent challenge for all three indices. At low the
-- indices o, var, h address one, two and three possible values. Every
-- response on the chosen seed is still red. These are semantic fibers
-- of a contextual premise, not new closed constructors at the boundary.
module Three where
  open import Wall1.PointIso using (Arrow)
  open Arrow
  open _⊆_

  codes : V → Code
  codes o = singleton
  codes low = Seed.palette o
  codes _ = Seed.palette low

  grow : ∀ {x y} → x ≤ y → codes x ⊆ codes y
  grow same = refl-in
  grow {y = o} least = refl-in
  grow {y = low} least = incl (λ { present → tt })
  grow {y = mid} least = incl (λ { present → tt })
  grow {y = red} least = incl (λ { present → tt })
  grow {y = blue} least = incl (λ { present → tt })
  grow {y = high} least = incl (λ { present → tt })
  grow (lower same) = up-two
    where
    up-two : Seed.palette o ⊆ Seed.palette low
    up-two = along Seed.A {test o} {test low} (both tt least)
  grow (lower (left same)) = along Seed.A {test o} {test low} (both tt least)
  grow (lower (right same)) = along Seed.A {test o} {test low} (both tt least)
  grow (lower (left ltop)) = along Seed.A {test o} {test low} (both tt least)
  grow (lower (right rtop)) = along Seed.A {test o} {test low} (both tt least)
  grow (left same) = refl-in
  grow (right same) = refl-in
  grow (left ltop) = refl-in
  grow (right rtop) = refl-in
  grow ltop = refl-in
  grow rtop = refl-in

  P : Family Line
  P = fam (λ g → codes (new g)) (λ q → grow (Ordered.entry q))

  legal : Legal P
  legal (extend _ o _) = single-code
  legal (extend _ low _) = palette-ok (test o)
  legal (extend _ mid _) = palette-ok (test low)
  legal (extend _ red _) = palette-ok (test low)
  legal (extend _ blue _) = palette-ok (test low)
  legal (extend _ high _) = palette-ok (test low)

  b : Term single (open-at P point)
  b = term (λ _ → red) (λ _ → present) (λ _ → same) (λ _ → tt)

  reply : (t : Term Line (constant unit)) → Term Line (pull P (index t))
  reply t = elim (pull P (lift drop)) (reindex b drop) t

  all-red : (t : Term Line (constant unit)) (g : Env Line) → value (reply t) g ≡ red
  all-red t g with value t g
  ... | o = refl
  ... | low = refl
  ... | mid = refl
  ... | red = refl
  ... | blue = refl
  ... | high = refl

  result : Term Line (constant unit) → Code
  result t = fiber (pull P (index t)) (test low)

  Injects : {A B : Code} → Arrow A B → Set
  Injects {A} f = ∀ {x y} (p : has A x) (q : has A y) → send f p ≡ send f q → x ≡ y

  different : red ≡ blue → Empty
  different ()

  unique-value : ∀ {x y} → Red x → Red y → x ≡ y
  unique-value present present = refl

  two-one : (f : Arrow (result var) (result at0)) → Injects f → Empty
  two-one f inj = different (inj {red} {blue} tt tt
    (unique-value (lands f {red} tt) (lands f {blue} tt)))

  three-one : (f : Arrow (result h) (result at0)) → Injects f → Empty
  three-one f inj = different (inj {red} {blue} tt tt
    (unique-value (lands f {red} tt) (lands f {blue} tt)))

  -- In the middle fiber comparable values are equal.
  discrete : ∀ {x y} → Seed.colors o x → Seed.colors o y → x ≤ y → x ≡ y
  discrete _ _ same = refl
  discrete () _ least
  discrete () _ (lower _)
  discrete () _ (left _)
  discrete () _ (right _)
  discrete _ () ltop
  discrete _ () rtop

  three-two : (f : Arrow (result h) (result var)) → Injects f → Empty
  three-two f inj with inj {red} {high} tt present
    (discrete (lands f {red} tt) (lands f {high} present) (mono f tt present ltop))
  ... | ()
