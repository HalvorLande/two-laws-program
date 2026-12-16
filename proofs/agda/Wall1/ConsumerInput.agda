{-# OPTIONS --safe --without-K #-}

-- An old context can supply the method and even support arbitrary
-- functions, sums and universe levels without supplying the fresh call.
-- Terms have values at every environment and preserve a unary predicate
-- on designated environments. Only the latter support closed inputs.
-- This is a model of the displayed rules. A semantic solution does
-- not automatically yield a program. Applying a semantic impossibility
-- to a checker requires soundness of the licensed rules in this model.
module Wall1.ConsumerInput where

open import Agda.Primitive using (Level; lzero; lsuc; _⊔_)
open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Agda.Builtin.Unit using (⊤; tt)
open import LawV2.SelfContainmentGenerativity using (⊥)

private
  variable
    g d c a b : Level

infix 3 ¬_
¬_ : Set a → Set a
¬ A = A → ⊥

record Ctx (g : Level) : Set (lsuc g) where
  constructor ctx
  field
    Base : Set g
    Good : Base → Set g
open Ctx public

record Map (Δ : Ctx d) (Γ : Ctx g) : Set (d ⊔ g) where
  constructor map
  field
    run : Base Δ → Base Γ
    maps : ∀ δ → Good Δ δ → Good Γ (run δ)
open Map public

record Ty (Γ : Ctx g) (a : Level) : Set (g ⊔ lsuc a) where
  constructor family
  field
    Carrier : Base Γ → Set a
    Marked : ∀ γ → Good Γ γ → Carrier γ → Set a
open Ty public

record Tm {Γ : Ctx g} (A : Ty Γ a) : Set (g ⊔ a) where
  constructor term
  field
    value : ∀ γ → Carrier A γ
    valid : ∀ γ p → Marked A γ p (value γ)
open Tm public

private
  variable
    Γ : Ctx g
    Δ : Ctx d
    Θ : Ctx c
    A : Ty Γ a

id : Map Γ Γ
id = map (λ γ → γ) (λ γ p → p)

infixr 9 _∘_
_∘_ : Map Δ Γ → Map Θ Δ → Map Θ Γ
σ ∘ τ = map (λ θ → run σ (run τ θ)) (λ θ p → maps σ (run τ θ) (maps τ θ p))

left-id : (σ : Map Δ Γ) → id ∘ σ ≡ σ
left-id σ = refl

right-id : (σ : Map Δ Γ) → σ ∘ id ≡ σ
right-id σ = refl

assoc : ∀ {i} {Ξ : Ctx i} (σ : Map Δ Γ) (τ : Map Θ Δ) (ρ : Map Ξ Θ) →
        (σ ∘ τ) ∘ ρ ≡ σ ∘ (τ ∘ ρ)
assoc σ τ ρ = refl

infixl 10 _[_] _⟦_⟧
_[_] : Ty Γ a → Map Δ Γ → Ty Δ a
A [ σ ] = family (λ δ → Carrier A (run σ δ)) (λ δ p → Marked A (run σ δ) (maps σ δ p))

_⟦_⟧ : Tm A → (σ : Map Δ Γ) → Tm (A [ σ ])
t ⟦ σ ⟧ = term (λ δ → value t (run σ δ)) (λ δ p → valid t (run σ δ) (maps σ δ p))

type-id : (A : Ty Γ a) → A [ id ] ≡ A
type-id A = refl

term-id : (t : Tm A) → t ⟦ id ⟧ ≡ t
term-id t = refl

type-comp : (A : Ty Γ a) (σ : Map Δ Γ) (τ : Map Θ Δ) → A [ σ ] [ τ ] ≡ A [ σ ∘ τ ]
type-comp A σ τ = refl

term-comp : (t : Tm A) (σ : Map Δ Γ) (τ : Map Θ Δ) → t ⟦ σ ⟧ ⟦ τ ⟧ ≡ t ⟦ σ ∘ τ ⟧
term-comp t σ τ = refl

-- Context extension handles arbitrary dependent premise telescopes.
-- A contextual operation is a term in the extended context.
ε : Ctx lzero
ε = ctx ⊤ (λ _ → ⊤)

empty : Map Γ ε
empty = map (λ _ → tt) (λ _ _ → tt)

terminal : (σ : Map Γ ε) → σ ≡ empty
terminal σ = refl

infixl 7 _▹_
_▹_ : (Γ : Ctx g) → Ty Γ a → Ctx (g ⊔ a)
Γ ▹ A = ctx (Σ (Base Γ) (Carrier A)) (λ z → Σ (Good Γ (fst z)) λ p →
  Marked A (fst z) p (snd z))

π : (A : Ty Γ a) → Map (Γ ▹ A) Γ
π A = map fst (λ _ → fst)

var : (A : Ty Γ a) → Tm (A [ π A ])
var A = term snd (λ _ → snd)

extend : (A : Ty Γ a) (σ : Map Δ Γ) → Tm (A [ σ ]) → Map Δ (Γ ▹ A)
extend A σ t = map (λ δ → run σ δ , value t δ) (λ δ p → maps σ δ p , valid t δ p)

insert : (A : Ty Γ a) → Tm A → Map Γ (Γ ▹ A)
insert A = extend A id

lift : (A : Ty Γ a) (σ : Map Δ Γ) → Map (Δ ▹ A [ σ ]) (Γ ▹ A)
lift A σ = extend A (σ ∘ π (A [ σ ])) (var (A [ σ ]))

projection : (A : Ty Γ a) (σ : Map Δ Γ) (t : Tm (A [ σ ])) →
             π A ∘ extend A σ t ≡ σ
projection A σ t = refl

variable-law : (A : Ty Γ a) (σ : Map Δ Γ) (t : Tm (A [ σ ])) →
               var A ⟦ extend A σ t ⟧ ≡ t
variable-law A σ t = refl

pair-map : (A : Ty Γ a) (σ : Map Δ Γ) (t : Tm (A [ σ ])) (τ : Map Θ Δ) →
           extend A σ t ∘ τ ≡ extend A (σ ∘ τ) (t ⟦ τ ⟧)
pair-map A σ t τ = refl

generic : (A : Ty Γ a) → extend A (π A) (var A) ≡ id
generic A = refl

reassemble : (A : Ty Γ a) (ρ : Map Δ (Γ ▹ A)) →
             extend A (π A ∘ ρ) (var A ⟦ ρ ⟧) ≡ ρ
reassemble A ρ = refl

-- The old grants can include dependent functions and sums. In
-- particular the obstruction below does not come from refusing λ.
Π : (A : Ty Γ a) → Ty (Γ ▹ A) b → Ty Γ (a ⊔ b)
Π A B = family (λ γ → (x : Carrier A γ) → Carrier B (γ , x))
  (λ γ p f → ∀ x q → Marked B (γ , x) (p , q) (f x))

lam : (A : Ty Γ a) (B : Ty (Γ ▹ A) b) → Tm B → Tm (Π A B)
lam A B t = term (λ γ x → value t (γ , x))
  (λ γ p x q → valid t (γ , x) (p , q))

app : (A : Ty Γ a) (B : Ty (Γ ▹ A) b) → Tm (Π A B) → (x : Tm A) → Tm (B [ insert A x ])
app A B f x = term (λ γ → value f γ (value x γ))
  (λ γ p → valid f γ p (value x γ) (valid x γ p))

beta : (A : Ty Γ a) (B : Ty (Γ ▹ A) b) (t : Tm B) (x : Tm A) →
       app A B (lam A B t) x ≡ t ⟦ insert A x ⟧
beta A B t x = refl

pi-map : (A : Ty Γ a) (B : Ty (Γ ▹ A) b) (σ : Map Δ Γ) →
         Π A B [ σ ] ≡ Π (A [ σ ]) (B [ lift A σ ])
pi-map A B σ = refl

lam-map : (A : Ty Γ a) (B : Ty (Γ ▹ A) b) (t : Tm B) (σ : Map Δ Γ) →
          lam A B t ⟦ σ ⟧ ≡ lam (A [ σ ]) (B [ lift A σ ]) (t ⟦ lift A σ ⟧)
lam-map A B t σ = refl

app-map : (A : Ty Γ a) (B : Ty (Γ ▹ A) b) (f : Tm (Π A B)) (x : Tm A) (σ : Map Δ Γ) →
          app A B f x ⟦ σ ⟧ ≡ app (A [ σ ]) (B [ lift A σ ]) (f ⟦ σ ⟧) (x ⟦ σ ⟧)
app-map A B f x σ = refl

Sum : (A : Ty Γ a) → Ty (Γ ▹ A) b → Ty Γ (a ⊔ b)
Sum A B = family (λ γ → Σ (Carrier A γ) (λ x → Carrier B (γ , x)))
  (λ γ p s → Σ (Marked A γ p (fst s)) λ q → Marked B (γ , fst s) (p , q) (snd s))

pair : (A : Ty Γ a) (B : Ty (Γ ▹ A) b) (x : Tm A) → Tm (B [ insert A x ]) → Tm (Sum A B)
pair A B x y = term (λ γ → value x γ , value y γ) (λ γ p → valid x γ p , valid y γ p)

first : (A : Ty Γ a) (B : Ty (Γ ▹ A) b) → Tm (Sum A B) → Tm A
first A B s = term (λ γ → fst (value s γ)) (λ γ p → fst (valid s γ p))

second : (A : Ty Γ a) (B : Ty (Γ ▹ A) b) (s : Tm (Sum A B)) →
         Tm (B [ insert A (first A B s) ])
second A B s = term (λ γ → snd (value s γ)) (λ γ p → snd (valid s γ p))

first-beta : (A : Ty Γ a) (B : Ty (Γ ▹ A) b) (x : Tm A) (y : Tm (B [ insert A x ])) →
             first A B (pair A B x y) ≡ x
first-beta A B x y = refl

second-beta : (A : Ty Γ a) (B : Ty (Γ ▹ A) b) (x : Tm A) (y : Tm (B [ insert A x ])) →
              second A B (pair A B x y) ≡ y
second-beta A B x y = refl

sum-map : (A : Ty Γ a) (B : Ty (Γ ▹ A) b) (σ : Map Δ Γ) →
          Sum A B [ σ ] ≡ Sum (A [ σ ]) (B [ lift A σ ])
sum-map A B σ = refl

sum-pair-map : (A : Ty Γ a) (B : Ty (Γ ▹ A) b) (x : Tm A) (y : Tm (B [ insert A x ]))
               (σ : Map Δ Γ) → pair A B x y ⟦ σ ⟧ ≡
                 pair (A [ σ ]) (B [ lift A σ ]) (x ⟦ σ ⟧) (y ⟦ σ ⟧)
sum-pair-map A B x y σ = refl

first-map : (A : Ty Γ a) (B : Ty (Γ ▹ A) b) (s : Tm (Sum A B)) (σ : Map Δ Γ) →
            first A B s ⟦ σ ⟧ ≡ first (A [ σ ]) (B [ lift A σ ]) (s ⟦ σ ⟧)
first-map A B s σ = refl

second-map : (A : Ty Γ a) (B : Ty (Γ ▹ A) b) (s : Tm (Sum A B)) (σ : Map Δ Γ) →
             second A B s ⟦ σ ⟧ ≡ second (A [ σ ]) (B [ lift A σ ]) (s ⟦ σ ⟧)
second-map A B s σ = refl

-- Tarski codes for all displayed families, one level up. A code
-- carries its predicate for designated elements in the second layer.
universe : (Γ : Ctx g) (a : Level) → Ty Γ (lsuc a)
universe Γ a = family (λ _ → Set a) (λ _ _ X → X → Set a)

universe-map : (σ : Map Δ Γ) → universe Γ a [ σ ] ≡ universe Δ a
universe-map σ = refl

code : (A : Ty Γ a) → Tm (universe Γ a)
code A = term (Carrier A) (Marked A)

El : Tm (universe Γ a) → Ty Γ a
El A = family (value A) (valid A)

decode : (A : Ty Γ a) → El (code A) ≡ A
decode A = refl

encode : (A : Tm (universe Γ a)) → code (El A) ≡ A
encode A = refl

code-map : (A : Ty Γ a) (σ : Map Δ Γ) → code A ⟦ σ ⟧ ≡ code (A [ σ ])
code-map A σ = refl

El-map : (A : Tm (universe Γ a)) (σ : Map Δ Γ) → El A [ σ ] ≡ El (A ⟦ σ ⟧)
El-map A σ = refl

-- Unit has only one designated element. Extra semantic environments
-- test open judgments. No Boolean or empty type is needed in the
-- object language to bind a fresh variable or posit a fresh family.
AtPoint : Bool → Set
AtPoint false = ⊤
AtPoint true = ⊥

U : (Γ : Ctx g) → Ty Γ lzero
U Γ = family (λ _ → Bool) (λ _ _ → AtPoint)

point : (Γ : Ctx g) → Tm (U Γ)
point Γ = term (λ _ → false) (λ _ _ → tt)

owner-map : (σ : Map Δ Γ) → U Γ [ σ ] ≡ U Δ
owner-map σ = refl

point-map : (σ : Map Δ Γ) → point Γ ⟦ σ ⟧ ≡ point Δ
point-map σ = refl

private
  standard : ∀ i → AtPoint i → i ≡ false
  standard false x = refl
  standard true ()

  only : (i : Bool) (p : AtPoint i) →
         term {A = U ε} (λ _ → i) (λ _ _ → p) ≡ point ε
  only false tt = refl
  only true ()

-- Uniqueness is equality of closed terms including their designated
-- data. It does not assume function extensionality.
closed : (x : Tm (U ε)) → x ≡ point ε
closed x = only (value x tt) (valid x tt tt)

all-closed : (x : Tm (U Γ)) (σ : Map ε Γ) → x ⟦ σ ⟧ ≡ point ε
all-closed x σ = closed (x ⟦ σ ⟧)

Family : Ctx g → Set (g ⊔ lsuc lzero)
Family Γ = Ty (Γ ▹ U Γ) lzero

Method : {Γ : Ctx g} → Family Γ → Set g
Method {Γ = Γ} P = Tm (P [ insert (U Γ) (point Γ) ])

-- A variable family admits this semantic assignment. The obstruction
-- does not require test to be definable by a closed expression.
test : (Γ : Ctx g) → Family Γ
test Γ = family (λ z → AtPoint (snd z)) (λ _ _ _ → ⊤)

seed : (Γ : Ctx g) → Method (test Γ)
seed Γ = term (λ _ → tt) (λ _ _ → tt)

private
  deliver : (P : Family Γ) → Method P → ∀ γ i → i ≡ false → Carrier P (γ , i)
  deliver P m γ .false refl = value m γ

  marked : (P : Family Γ) (m : Method P) → ∀ γ p i (q : AtPoint i) (e : i ≡ false) →
           Marked P (γ , i) (p , q) (deliver P m γ i e)
  marked P m γ p .false tt refl = valid m γ p

-- A caller supplies any image of the earlier parameters and one
-- argument in the receiving context. No coherence is required of the
-- proposed service. The criterion is pointwise on ALL environments.
module Call {Γ : Ctx g} {Δ : Ctx d} (σ : Map Δ Γ) (x : Tm (U Δ)) where
  target : Family Γ → Ty Δ lzero
  target P = P [ extend (U Γ) σ x ]

  Service : Set (g ⊔ d ⊔ lsuc lzero)
  Service = (P : Family Γ) → Method P → Tm (target P)

  Pinned : Set d
  Pinned = ∀ δ → value x δ ≡ false

  necessary : Service → Pinned
  necessary s δ = standard (value x δ) (value (s (test Γ) (seed Γ)) δ)

  sufficient : Pinned → Service
  sufficient at P m = term (λ δ → deliver P m (run σ δ) _ (at δ))
    (λ δ p → marked P m (run σ δ) (maps σ δ p) _ (valid x δ p) (at δ))

  obstruction : (δ : Base Δ) → value x δ ≡ true → ¬ Service
  obstruction δ eq s with value x δ | eq | necessary s δ
  ... | .true | refl | ()

-- At the constructor the positive solution is exactly the old method
-- pulled to the receiver. Every closed argument qualifies.
compute : (σ : Map Δ Γ) (P : Family Γ) (m : Method P) →
          Call.sufficient σ (point Δ) (λ _ → refl) P m ≡ m ⟦ σ ⟧
compute σ P m = refl

local : (σ : Map ε Γ) (x : Tm (U ε)) → Call.Service σ x
local σ x = Call.sufficient σ x (λ δ → standard (value x δ) (valid x δ tt))

-- The supplied service itself is coherent along every further map.
-- Here the evidence of a point argument is pulled back with the input.
service-map : (σ : Map Δ Γ) (x : Tm (U Δ)) (p : Call.Pinned σ x)
              (P : Family Γ) (m : Method P) (τ : Map Θ Δ) →
              Call.sufficient σ x p P m ⟦ τ ⟧ ≡
              Call.sufficient (σ ∘ τ) (x ⟦ τ ⟧) (λ θ → p (run τ θ)) P m
service-map σ x p P m τ = refl

-- This projection and variable are built entirely by the old rules.
-- The argument defeats even a caller that can choose a different
-- operation for every context and every input.
fresh : (Γ : Ctx g) → Tm (U (Γ ▹ U Γ))
fresh Γ = var (U Γ)

-- Every closed instance agrees with point by all-closed, even though
-- the generic argument itself differs.
distinct : ¬ (fresh ε ≡ point (ε ▹ U ε))
distinct e = different (at-input _ _ e)
  where
  at-input : ∀ (x y : Tm (U (ε ▹ U ε))) → x ≡ y → value x (tt , true) ≡ value y (tt , true)
  at-input x .x refl = refl
  different : ¬ (true ≡ false)
  different ()

blocked : (Γ : Ctx g) → Base Γ → ¬ Call.Service (π (U Γ)) (fresh Γ)
blocked Γ γ = Call.obstruction (π (U Γ)) (fresh Γ) (γ , true) refl

no-closed-to-open : ¬ ((Δ : Ctx lzero) (σ : Map Δ ε) (x : Tm (U Δ)) → Call.Service σ x)
no-closed-to-open s = blocked ε tt (s (ε ▹ U ε) (π (U ε)) (fresh ε))

no-contextual : ¬ (Tm (test ε))
no-contextual t = value t (tt , true)

no-section : ¬ (Tm (Π (U ε) (test ε)))
no-section f = value f tt true

-- Split weakening cannot repair a missing term. This includes adding
-- any contextual premise that already has a term in the old context.
descend : (A : Ty Γ a) (σ : Map Δ Γ) (τ : Map Γ Δ) →
          σ ∘ τ ≡ id → Tm (A [ σ ]) → Tm A
descend A σ τ e t = move _ _ e (t ⟦ τ ⟧)
  where
  move : ∀ ρ ρ′ → ρ ≡ ρ′ → Tm (A [ ρ ]) → Tm (A [ ρ′ ])
  move ρ .ρ refl u = u

weaken-back : (A : Ty Γ a) (B : Ty Γ b) → Tm B → Tm (A [ π B ]) → Tm A
weaken-back A B b t = t ⟦ insert B b ⟧

-- The explicit telescope of the one-nullary Use request. Here the
-- family itself is an object function. The motive lives at level 0,
-- and the type classifying motives lives at level 1.
module B3 where
  Families : Ty ε (lsuc lzero)
  Families = Π (U ε) (universe (ε ▹ U ε) lzero)

  ΓP : Ctx (lsuc lzero)
  ΓP = ε ▹ Families

  P : Family ΓP
  P = El (app (U X) (universe (X ▹ U X) lzero)
    (var Families ⟦ π (U ΓP) ⟧) (fresh ΓP))
    where X = ΓP ▹ U ΓP

  Datum : Ty ΓP lzero
  Datum = P [ insert (U ΓP) (point ΓP) ]

  Params : Ctx (lsuc lzero)
  Params = ΓP ▹ Datum

  motive : Family Params
  motive = P [ lift (U ΓP) (π Datum) ]

  method : Method motive
  method = var Datum

  Use : Ty Params lzero
  Use = Π (U Params) motive

  -- This assignment is a genuine closed map, preserving the predicate
  -- on both P and m. Only the later argument must remain open.
  actual : Map ε Params
  actual = extend Datum
    (extend Families id (lam (U ε) (universe (ε ▹ U ε) lzero) (code (test ε))))
    (seed ε)

  family-image : motive [ lift (U Params) actual ] ≡ test ε
  family-image = refl

  method-image : method ⟦ actual ⟧ ≡ seed ε
  method-image = refl

  contextual-fails : ¬ Tm motive
  contextual-fails f = no-contextual (f ⟦ lift (U Params) actual ⟧)

  section-fails : ¬ Tm Use
  section-fails f = no-section (f ⟦ actual ⟧)

  -- A further contextual hypothesis with an interpretation over
  -- the old generic context cannot unblock the application.
  still-blocked : (B : Ty (Params ▹ U Params) a) → Tm B → ¬ Tm (motive [ π B ])
  still-blocked B b t = contextual-fails (weaken-back motive B b t)

  -- Arbitrary public parameter choices admit the individual calls
  -- when their arguments are closed. These include the linked point
  -- computation and its exact method under the same assignment.
  closed-call : (σ : Map ε Params) (x : Tm (U ε)) →
                Tm (motive [ extend (U Params) σ x ])
  closed-call σ x = local σ x motive method

  closed-compute : (σ : Map ε Params) → closed-call σ (point ε) ≡ method ⟦ σ ⟧
  closed-compute σ = refl
