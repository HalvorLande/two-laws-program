{-# OPTIONS --safe --without-K #-}

module Wall1.PointModel where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Agda.Builtin.Unit using (⊤; tt)
open import Agda.Primitive using (Level; _⊔_)

-- A model of the positive contextual rules. Keep the distinction
-- between open stages and closed observations. A closed Unit value
-- must be the constructor. Open equality is tested at ALL stages.
data Empty : Set where

data V : Set where
  o low mid red blue high : V

-- o < low < mid < {red,blue} < high. No comparison between the colors.
infix 4 _≤_
data _≤_ : V → V → Set where
  same : ∀ {x} → x ≤ x
  least : ∀ {x} → o ≤ x
  lower : ∀ {x} → mid ≤ x → low ≤ x
  left : ∀ {x} → red ≤ x → mid ≤ x
  right : ∀ {x} → blue ≤ x → mid ≤ x
  ltop : red ≤ high
  rtop : blue ≤ high

chain : ∀ {x y z} → x ≤ y → y ≤ z → x ≤ z
chain same q = q
chain least q = least
chain (lower p) q = lower (chain p q)
chain (left p) q = left (chain p q)
chain (right p) q = right (chain p q)
chain ltop same = ltop
chain rtop same = rtop

raise : V → V
raise o = mid
raise low = mid
raise x = x

inflation : ∀ x → x ≤ raise x
inflation o = least
inflation low = lower same
inflation mid = same
inflation red = same
inflation blue = same
inflation high = same

floor : ∀ x → mid ≤ raise x
floor o = same
floor low = same
floor mid = same
floor red = left same
floor blue = right same
floor high = left ltop

raises : ∀ {x y} → x ≤ y → raise x ≤ raise y
raises same = same
raises {y = y} least = floor y
raises {y = y} (lower p) = floor y
raises {y = y} (left p) = floor y
raises {y = y} (right p) = floor y
raises ltop = ltop
raises rtop = rtop

-- The same response for all motives. Raising at a nonpoint is
-- licensed by closure of each fiber. It computes at the point.
run : V → V → V
run b o = b
run b _ = raise b

rises : ∀ b x → b ≤ run b x
rises b o = same
rises b low = inflation b
rises b mid = inflation b
rises b red = inflation b
rises b blue = inflation b
rises b high = inflation b

nonpoint : ∀ {x y} → x ≤ y → (x ≡ o → Empty) → y ≡ o → Empty
nonpoint same nz = nz
nonpoint least nz e = nz refl
nonpoint (lower (left ())) nz refl
nonpoint (lower (right ())) nz refl
nonpoint (left ()) nz refl
nonpoint (right ()) nz refl
nonpoint ltop nz ()
nonpoint rtop nz ()

raised : ∀ b {x} → (x ≡ o → Empty) → run b x ≡ raise b
raised b {o} nz with nz refl
... | ()
raised b {low} _ = refl
raised b {mid} _ = refl
raised b {red} _ = refl
raised b {blue} _ = refl
raised b {high} _ = refl

increases : ∀ {b c x y} → b ≤ c → x ≤ y → run b x ≤ run c y
increases {b} {c} {x} {y} p q with x
... | o = chain p (rises c y)
... | low rewrite raised c (nonpoint q (λ ())) = raises p
... | mid rewrite raised c (nonpoint q (λ ())) = raises p
... | red rewrite raised c (nonpoint q (λ ())) = raises p
... | blue rewrite raised c (nonpoint q (λ ())) = raises p
... | high rewrite raised c (nonpoint q (λ ())) = raises p

-- A frame is an ordered set of environments with designated standard
-- ones. We use preorders. Standardness need not be upward closed.
record Frame (l : Level) : Set (Agda.Primitive.lsuc l) where
  field
    Env : Set l
    rel : Env → Env → Set l
    std : Env → Set l
    ident : ∀ {x} → rel x x
    compose : ∀ {x y z} → rel x y → rel y z → rel x z
open Frame

private
  variable
    l k j : Level
    Γ : Frame l
    Δ : Frame k
    Θ : Frame j

record Map (X : Frame l) (Y : Frame k) : Set (l ⊔ k) where
  constructor map
  field
    act : Env X → Env Y
    mono : ∀ {x y} → rel X x y → rel Y (act x) (act y)
    ground : ∀ {x} → std X x → std Y (act x)
open Map

identity : Map Γ Γ
identity = map (λ g → g) (λ h → h) (λ h → h)

infixr 8 _∘_
_∘_ : Map Δ Θ → Map Γ Δ → Map Γ Θ
f ∘ g = map (λ x → act f (act g x))
             (λ h → mono f (mono g h)) (λ h → ground f (ground g h))

single : Frame Agda.Primitive.lzero
Env single = ⊤
rel single _ _ = ⊤
std single _ = ⊤
ident single = tt
compose single _ _ = tt

-- Small codes live at the next metalevel. Classification includes
-- families with an empty point fiber. No Pi closure is assumed.
record Code : Set₁ where
  constructor code
  field
    has : V → Set
    closed : ∀ {v} → has v → has (raise v)
    standard : V → Set
    thin : ∀ {v} (a b : has v) → a ≡ b
open Code

record _⊆_ (A B : Code) : Set where
  constructor incl
  field up : ∀ {x} → has A x → has B x
open _⊆_

record Family (X : Frame l) : Set (Agda.Primitive.lsuc l) where
  constructor fam
  field
    fiber : Env X → Code
    along : ∀ {x y} → rel X x y → fiber x ⊆ fiber y
open Family

constant : Code → Family Γ
constant A = fam (λ _ → A) (λ _ → incl (λ p → p))

record Term (X : Frame l) (A : Family X) : Set l where
  constructor term
  field
    value : Env X → V
    member : ∀ g → has (fiber A g) (value g)
    increasing : ∀ {g h} → rel X g h → value g ≤ value h
    canonical : ∀ {g} → std X g → standard (fiber A g) (value g)
open Term

-- Substitutions preserve the distinguished observations.
pull : Family Γ → Map Δ Γ → Family Δ
pull A σ = fam (λ d → fiber A (act σ d)) (λ h → along A (mono σ h))

reindex : ∀ {A} → Term Γ A → (σ : Map Δ Γ) → Term Δ (pull A σ)
reindex t σ = term (λ d → value t (act σ d)) (λ d → member t (act σ d))
                   (λ p → increasing t (mono σ p)) (λ p → canonical t (ground σ p))

-- An extended environment retains the old one and one typed value.
record Ext (X : Frame l) (A : Family X) : Set l where
  constructor extend
  field
    old : Env X
    new : V
    valid : has (fiber A old) new
open Ext

record Ordered {X : Frame l} {A : Family X} (g h : Ext X A) : Set l where
  constructor both
  field
    base : rel X (old g) (old h)
    entry : new g ≤ new h
open Ordered

record Standard {X : Frame l} {A : Family X} (g : Ext X A) : Set l where
  constructor ready
  field
    previous : std X (old g)
    last : standard (fiber A (old g)) (new g)
open Standard

context : (A : Family Γ) → Frame _
Env (context {Γ = Γ} A) = Ext Γ A
rel (context A) = Ordered
std (context A) = Standard
ident (context {Γ = Γ} A) = both (ident Γ) same
compose (context {Γ = Γ} A) p q =
  both (compose Γ (base p) (base q)) (chain (entry p) (entry q))

forget : {A : Family Γ} → Map (context A) Γ
forget = map old base previous

variable-at : (A : Family Γ) → Term (context A) (pull A forget)
variable-at A = term new valid entry last

section : {A : Family Γ} → Term Γ A → Map Γ (context A)
section {Γ = Γ} t = map (λ g → extend g (value t g) (member t g))
                         (λ p → both p (increasing t p)) (λ p → ready p (canonical t p))

unit : Code
unit = code (λ _ → ⊤) (λ _ → tt) (λ x → x ≡ o) (λ _ _ → refl)

point : Term Γ (constant unit)
point = term (λ _ → o) (λ _ → tt) (λ _ → same) (λ _ → refl)

closed-unit : (t : Term single (constant unit)) → value t tt ≡ o
closed-unit t = canonical t tt

-- Any small motive in the extended context. Inclusions constrain
-- accessible values only. A standard input is literally the point.
U : Frame l → Frame l
U Γ = context (constant {Γ = Γ} unit)

embed : (Γ : Frame l) → Env Γ → V → Env (U Γ)
embed Γ g x = extend g x tt

open-at : Family (U Γ) → Term Γ (constant unit) → Family Γ
open-at {Γ = Γ} A x = fam (λ g → fiber A (embed Γ g (value x g)))
  (λ p → along A (both p (increasing x p)))

-- Canonicalization of the irrelevant unit membership proof.
point-good : (x : Term Γ (constant unit)) → ∀ {g} → std Γ g → value x g ≡ o
point-good x = canonical x

plain : (A : Family (U Γ)) → Term Γ (open-at A point) →
        (x : Term Γ (constant unit)) → Term Γ (open-at A x)
value (plain A b x) g = value b g
member (plain {Γ = Γ} A b x) g = up
  (along A {embed Γ g o} {embed Γ g (value x g)} (both (ident Γ) least)) (member b g)
increasing (plain A b x) = increasing b
canonical (plain A b x) p rewrite point-good x p = canonical b p

stays : ∀ (B : Code) {v} → has B v → (z : V) → has B (run v z)
stays B p o = p
stays B p low = closed B p
stays B p mid = closed B p
stays B p red = closed B p
stays B p blue = closed B p
stays B p high = closed B p

elim : (A : Family (U Γ)) → Term Γ (open-at A point) →
       (x : Term Γ (constant unit)) → Term Γ (open-at A x)
value (elim A b x) g = run (value b g) (value x g)
member (elim A b x) g = stays (fiber (open-at A x) g) (member (plain A b x) g) (value x g)
increasing (elim A b x) p = increases (increasing b p) (increasing x p)
canonical (elim A b x) p rewrite point-good x p = canonical b p

beta : (A : Family (U Γ)) (b : Term Γ (open-at A point)) (g : Env Γ) →
       value (elim A b point) g ≡ value b g
beta A b g = refl

-- The same element cannot be distinguished by membership evidence.
cong : ∀ {l k} {A : Set l} {B : Set k} (f : A → B) {x y} → x ≡ y → f x ≡ f y
cong f refl = refl

point-edge : (A : Family (U Γ)) (b : Term Γ (open-at A point)) (g : Env Γ) →
  act (section (elim A b point)) g ≡ act (section b) g
point-edge A b g = cong (extend g (value b g))
  (thin (fiber (open-at A point) g) (member (elim A b point) g) (member b g))

change : ∀ {l k} {X : Set l} (B : X → Set k) {x y} → x ≡ y → B x → B y
change B refl d = d

-- Predicate replacement along the constructor rule preserves the value.
replace-at-point : (A : Family (U Γ)) (b : Term Γ (open-at A point))
  (D : Family (context (open-at A point))) →
  Term Γ (pull D (section (elim A b point))) → Term Γ (pull D (section b))
value (replace-at-point A b D t) = value t
member (replace-at-point A b D t) g =
  change (λ e → has (fiber D e) (value t g)) (point-edge A b g) (member t g)
increasing (replace-at-point A b D t) = increasing t
canonical (replace-at-point A b D t) {g} p =
  change (λ e → standard (fiber D e) (value t g)) (point-edge A b g) (canonical t p)

lift : Map Δ Γ → Map (U Δ) (U Γ)
act (lift {Γ = Γ} σ) g = embed Γ (act σ (old g)) (new g)
mono (lift σ) p = both (mono σ (base p)) (entry p)
ground (lift σ) p = ready (ground σ (previous p)) (last p)

subst-elim : (A : Family (U Γ)) (b : Term Γ (open-at A point))
             (x : Term Γ (constant unit)) (σ : Map Δ Γ) (g : Env Δ) →
  value (reindex (elim A b x) σ) g ≡
  value (elim (pull A (lift σ)) (reindex b σ) (reindex x σ)) g
subst-elim A b x σ g = refl

-- Open Unit at a single free variable. No input of closed Unit type
-- can distinguish these programs, but they do not agree as open maps.
Line = U single
var : Term Line (constant unit)
var = variable-at (constant unit)

test : V → Env Line
test = embed single tt

h : Term Line (constant unit)
h = elim (constant unit) point var

at-standard : (t : Term Line (constant unit)) → value t (test o) ≡ o
at-standard t = canonical t (ready tt refl)

neq-to-point : value h (test low) ≡ value (point {Γ = Line}) (test low) → Empty
neq-to-point ()

neq-to-input : value h (test low) ≡ value var (test low) → Empty
neq-to-input ()

-- A legal motive can turn on above the point. Each threshold
-- includes one red payload once the threshold has been reached.
data Red : V → Set where
  present : Red red

singleton none : Code
singleton = code Red (λ { present → present }) (λ _ → ⊤) (λ { present present → refl })
none = code (λ _ → Empty) (λ ()) (λ _ → ⊤) (λ ())

on : V → Code
on o = none
on _ = singleton

threshold : V → Code
threshold high = singleton
threshold red = singleton
threshold blue = singleton
threshold _ = none

empty-in : ∀ {B} → none ⊆ B
empty-in = incl (λ ())

refl-in : ∀ {A} → A ⊆ A
refl-in = incl (λ x → x)

on-up : ∀ {x y} → x ≤ y → on x ⊆ on y
on-up same = refl-in
on-up least = empty-in
on-up (lower same) = refl-in
on-up (lower (left same)) = refl-in
on-up (lower (right same)) = refl-in
on-up (lower (left ltop)) = refl-in
on-up (lower (right rtop)) = refl-in
on-up (left same) = refl-in
on-up (right same) = refl-in
on-up (left ltop) = refl-in
on-up (right rtop) = refl-in
on-up ltop = refl-in
on-up rtop = refl-in

threshold-up : ∀ {x y} → x ≤ y → threshold x ⊆ threshold y
threshold-up same = refl-in
threshold-up least = empty-in
threshold-up (lower _) = empty-in
threshold-up (left _) = empty-in
threshold-up (right _) = empty-in
threshold-up ltop = refl-in
threshold-up rtop = refl-in

middle : V → Code
middle o = none
middle low = none
middle _ = singleton

middle-up : ∀ {x y} → x ≤ y → middle x ⊆ middle y
middle-up same = refl-in
middle-up least = empty-in
middle-up (lower _) = empty-in
middle-up (left same) = refl-in
middle-up (right same) = refl-in
middle-up (left ltop) = refl-in
middle-up (right rtop) = refl-in
middle-up ltop = refl-in
middle-up rtop = refl-in

late higher middle-family : Family Line
middle-family = fam (λ e → middle (new e)) (λ h → middle-up (entry h))
late = fam (λ e → on (new e)) (λ h → on-up (entry h))
higher = fam (λ e → threshold (new e)) (λ h → threshold-up (entry h))

-- A transfer may choose a different witness. Evaluate it at one
-- nonstandard environment. The source has a value, the target none.
drop : Map Line single
drop = forget

index : Term Line (constant unit) → Map Line Line
index z = lift drop ∘ section z

Transfer : Term Line (constant unit) → Term Line (constant unit) → Set₁
Transfer s t = (A : Family Line) → Term
  (context (pull A (index s))) (pull (pull A (index t)) forget)

at0 : Term Line (constant unit)
at0 = point

no-return : Transfer var at0 → Empty
no-return f = member (f late) (extend (test low) red present)

no-h-return : Transfer h at0 → Empty
no-h-return f = member (f late) (extend (test low) red present)

no-x-to-h : Transfer var h → Empty
no-x-to-h f = member (f higher) (extend (test red) red present)

no-h-to-x : Transfer h var → Empty
no-h-to-x f = member (f middle-family) (extend (test low) red present)

-- Stronger obstruction. Supply a public seed in advance. Returning
-- some element would now be trivial. The requested return has to
-- recover ANY independently supplied witness at the constructor.
module Seed where
  colors : V → V → Set
  colors _ red = ⊤
  colors _ blue = ⊤
  colors x high = has (on x) red
  colors _ _ = Empty

  colors-raise : ∀ {x v} → colors x v → colors x (raise v)
  colors-raise {v = o} ()
  colors-raise {v = low} ()
  colors-raise {v = mid} ()
  colors-raise {v = red} p = p
  colors-raise {v = blue} p = p
  colors-raise {v = high} p = p

  unique : ∀ {x v} (p q : colors x v) → p ≡ q
  unique {v = o} ()
  unique {v = low} ()
  unique {v = mid} ()
  unique {v = red} _ _ = refl
  unique {v = blue} _ _ = refl
  unique {x} {high} p q = thin (on x) p q

  palette : V → Code
  palette x = code (colors x) (λ {v} → colors-raise {x} {v}) (λ _ → ⊤) (λ {v} → unique {x} {v})

  include : ∀ {x y v} → x ≤ y → colors x v → colors y v
  include {v = o} _ ()
  include {v = low} _ ()
  include {v = mid} _ ()
  include {v = red} _ p = p
  include {v = blue} _ p = p
  include {v = high} q p = up (on-up q) p

  A : Family Line
  A = fam (λ g → palette (new g)) (λ h → incl (λ {v} → include {v = v} (entry h)))

  Data = context A
  seed : Term single (open-at A point)
  seed = term (λ _ → red) (λ _ → tt) (λ _ → same) (λ _ → tt)

  from-seed : Term Line A
  from-seed = term (value t) (member t) (increasing t) (canonical t)
    where t = elim (pull A (lift drop)) (reindex seed drop) var

  -- A valid return if no equation is asked of it.
  Back = Term Data (constant (palette o))
  ignore : Back
  ignore = term (λ _ → red) (λ _ → tt) (λ _ → same) (λ _ → tt)

  R B H : Env Data
  R = extend (test o) red tt
  B = extend (test o) blue tt
  H = extend (test low) high present

  law : Back → Set
  law f = (v : V) (p : colors o v) → value f (extend (test o) v p) ≡ v

  no-upper : (v : V) → colors o v → red ≤ v → blue ≤ v → Empty
  no-upper o ()
  no-upper low ()
  no-upper mid ()
  no-upper red _ _ ()
  no-upper blue _ () _
  no-upper high ()

  impossible : (f : Back) → law f → Empty
  impossible f eq = no-upper (value f H) (member f H)
    (change (_≤ value f H) (eq red tt)
      (increasing f {R} {H} (both (both tt least) ltop)))
    (change (_≤ value f H) (eq blue tt)
      (increasing f {B} {H} (both (both tt least) rtop)))
