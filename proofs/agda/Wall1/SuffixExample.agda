{-# OPTIONS --safe --without-K #-}

module Wall1.SuffixExample where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Unit using (⊤; tt)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Wall1.PointModel
open import Wall1.PointIso using (Upper; first-color; second-color; ceiling; upper)
open import Wall1.PointTests using (Legal; module Return)
open import Wall1.SuffixCriterion using (module Test)
open Frame
open Map
open Term
open Family
open Code
open Ext
open Ordered
open Standard
open _⊆_

-- The early program e is retained in Γ.e.U. Erasing it and keeping
-- only the generated d asks for substantially more than point beta.
module Generated where
  D : Family Line
  D = constant unit
  open Return D

  read : Back
  read = variable-at D

  at-point : Law read
  at-point _ = refl

  recover : Back → Set
  recover f = ∀ x a → value f (extend (test x) (run a x) tt) ≡ a

  erased : (f : Back) → recover f → Empty
  erased f law = change (λ v → v ≡ low → Empty) (sym (law low o)) (λ ()) (law low low)
    where
    sym : ∀ {x y : V} → x ≡ y → y ≡ x
    sym refl = refl

-- Red and high are old, blue arrives after the point. Higher stages
-- include all three. The old value is actually recoverable from every
-- generated instance here, but full dependent extension still fails.
module Fork where
  group : V → V → Set
  group z red = ⊤
  group z high = ⊤
  group z blue = has (on z) red
  group _ _ = Empty

  closes : ∀ z {v} → group z v → group z (raise v)
  closes z {o} ()
  closes z {low} ()
  closes z {mid} ()
  closes z {red} p = p
  closes z {blue} p = p
  closes z {high} p = p

  unique : ∀ z {v} (p q : group z v) → p ≡ q
  unique z {o} ()
  unique z {low} ()
  unique z {mid} ()
  unique z {red} _ _ = refl
  unique z {blue} p q = thin (on z) p q
  unique z {high} _ _ = refl

  colors : ∀ z {v} → group z v → Upper v
  colors z {o} ()
  colors z {low} ()
  colors z {mid} ()
  colors z {red} _ = first-color
  colors z {blue} _ = second-color
  colors z {high} _ = ceiling

  grows : ∀ {x y v} → x ≤ y → group x v → group y v
  grows {v = o} _ ()
  grows {v = low} _ ()
  grows {v = mid} _ ()
  grows {v = red} _ _ = tt
  grows {v = blue} h p = up (on-up h) p
  grows {v = high} _ _ = tt

  D : Family Line
  fiber D x = code (group (new x)) (λ {v} → closes (new x) {v}) (λ _ → ⊤) (λ {v} → unique (new x) {v})
  up (along D h) {v} p = grows {v = v} (entry h) p

  licensed : Legal D
  licensed x = upper (λ {v} → colors (new x) {v})

  open Return D
  module T = Test D (λ {v} → colors o {v})

  seed : Term single (open-at D point)
  seed = term (λ _ → red) (λ _ → tt) (λ _ → same) (λ _ → tt)

  convert : V → V
  convert red = red
  convert _ = high

  valid-old : ∀ v → group o (convert v)
  valid-old red = tt
  valid-old o = tt
  valid-old low = tt
  valid-old mid = tt
  valid-old blue = tt
  valid-old high = tt

  order : ∀ {v w} → Upper v → v ≤ w → convert v ≤ convert w
  order first-color same = same
  order first-color ltop = ltop
  order second-color same = same
  order second-color rtop = same
  order ceiling same = same

  B : Back
  value B x = convert (new x)
  member B x = valid-old (new x)
  increasing B {x} h = order (colors (new (old x)) {new x} (valid x)) (entry h)
  canonical B p = tt

  recovers : ∀ x {a} (p : group o a) →
             value B (extend (test x) (run a x) (stays (F x) (grows {o} {x} {a} least p) x)) ≡ a
  recovers x {o} ()
  recovers x {low} ()
  recovers x {mid} ()
  recovers x {blue} ()
  recovers o {red} p = refl
  recovers low {red} p = refl
  recovers mid {red} p = refl
  recovers red {red} p = refl
  recovers blue {red} p = refl
  recovers high {red} p = refl
  recovers o {high} p = refl
  recovers low {high} p = refl
  recovers mid {high} p = refl
  recovers red {high} p = refl
  recovers blue {high} p = refl
  recovers high {high} p = refl

  computes : Law B
  computes {v} p = recovers o {v} p

  -- C(x,red)={red}, C(x,blue)={blue}, C(x,high)={red,blue}.
  -- Every fiber has a value. The old dependent client always says red.
  data Choice : V → V → Set where
    one : Choice red red
    two : Choice blue blue
    r : Choice high red
    b : Choice high blue

  stable : ∀ {d v} → Choice d v → Choice d (raise v)
  stable one = one
  stable two = two
  stable r = r
  stable b = b

  thinC : ∀ {d v} (p q : Choice d v) → p ≡ q
  thinC one one = refl
  thinC two two = refl
  thinC r r = refl
  thinC b b = refl

  next : ∀ {d e v} → d ≤ e → Choice d v → Choice e v
  next same p = p
  next ltop one = r
  next rtop two = b

  C : Family Data
  fiber C x = code (Choice (new x)) stable (λ _ → ⊤) thinC
  up (along C h) = next (entry h)

  allowed : Legal C
  allowed x = upper (λ { one → first-color ; two → second-color ;
                          r → first-color ; b → second-color })

  each : ∀ (x : Env Data) → Σ V (has (fiber C x))
  each (extend _ o ())
  each (extend _ low ())
  each (extend _ mid ())
  each (extend _ red _) = red , one
  each (extend _ blue _) = blue , two
  each (extend _ high _) = red , r

  before : ∀ {v} → group o v → Choice v red
  before {o} ()
  before {low} ()
  before {mid} ()
  before {red} _ = one
  before {blue} ()
  before {high} _ = r

  client : Term T.Old (pull C T.i)
  value client _ = red
  member client x = before {new x} (valid x)
  increasing client p = same
  canonical client p = tt

  -- There is not even a monotone section without the point equation.
  contradiction : ∀ {u v w} → Choice red u → Choice blue v →
                  Choice high w → u ≤ w → v ≤ w → Empty
  contradiction one two r _ ()
  contradiction one two b () _

  failed : Term Data C → Empty
  failed t = contradiction (member t R) (member t B′) (member t H)
    (increasing t {R} {H} (both (both tt same) ltop))
    (increasing t {B′} {H} (both (both tt same) rtop))
    where
    R = at {low} {red} tt
    B′ = at {low} {blue} present
    H = at {low} {high} tt

  no-lift : T.All → Empty
  no-lift all = failed (fst (all C allowed client))
