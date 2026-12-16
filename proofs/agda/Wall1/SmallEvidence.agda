{-# OPTIONS --safe --without-K #-}

-- Raw source inversion in a fixed terminal context
--   y:Unit, Q:[Unit]Sort0, d:Q(x), followed by k local Unit binders.
-- One rule for Unit elimination. Its motive is ANY expression that
-- checks at Sort0 in the extended context. No object functions, sums,
-- large elimination, eta, additional globals or equality reflection.
module Wall1.SmallEvidence where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import LawV2.SelfContainmentGenerativity using
  (_≤_; _<_; z≤n; s≤s; ≤-refl; ≤-trans; ¬_; inl; inr; sym)
open import Wall1.TransportAnchor using
  (Expr; sort; local; meta; unit-type; point; elim)
import Wall1.OpenNormalization as O
open O using (Term; star; z; R; _≈_)
import Wall1.DirectedEvidence as D
open D using (_↝_)

private
  variable
    i j k : Nat
    e a b A t r : Expr
    x u v : Term zero

y d : Expr
y = meta 0 []
d = meta 2 []

Q : Expr → Expr
Q t = meta 1 (t ∷ [])

-- Capture-avoiding local substitution on the four-rule syntax.
-- The only admitted meta applications are y, Q[t] and d. Other
-- arities and object constructors are never assigned a type here.
private
  lift : (Nat → Nat) → Nat → Nat
  lift f zero = zero
  lift f (suc j) = suc (f j)

  rename : (Nat → Nat) → Expr → Expr
  rename f (local i) = local (f i)
  rename f (meta i (e ∷ [])) = meta i (rename f e ∷ [])
  rename f (elim A b t) = elim (rename (lift f) A) (rename f b) (rename f t)
  rename f e = e

  under : (Nat → Expr) → Nat → Expr
  under f zero = local zero
  under f (suc i) = rename suc (f i)

  replace : (Nat → Expr) → Expr → Expr
  replace f (local i) = f i
  replace f (meta i (e ∷ [])) = meta i (replace f e ∷ [])
  replace f (elim A b t) = elim (replace (under f) A) (replace f b) (replace f t)
  replace f e = e

  push : ∀ {X : Set} → X → (Nat → X) → Nat → X
  push x ρ zero = x
  push x ρ (suc i) = ρ i

inst : Expr → Expr → Expr
inst A e = replace (push e local) A

render : Term zero → Expr
render star = point
render z = y
render (R a t) = elim unit-type (render a) (render t)

Env : Set
Env = Nat → Term zero

-- Only index expressions are evaluated. The default clause is never
-- reached on an index, a fact established by inversion below.
value : Env → Expr → Term zero
value ρ (local i) = ρ i
value ρ (meta 0 []) = z
value ρ point = star
value ρ (elim unit-type a b) = R (value ρ a) (value ρ b)
value ρ _ = star

-- Permit any conversion of two checked Unit indices that holds
-- modulo constructor beta under all instantiations of local binders.
-- At zero binders this is precisely the open comparison at y.
Equivalent : Expr → Expr → Set
Equivalent a b = ∀ ρ → value ρ a ≈ value ρ b

data Typed (x : Term zero) (k : Nat) : Expr → Expr → Set where
  universe : ∀ i → Typed x k (sort i) (sort (suc i))
  raise : ∀ {e i j} → Typed x k e (sort i) → i ≤ j → Typed x k e (sort j)
  formation : Typed x k unit-type (sort 0)
  intro : Typed x k point unit-type
  mark : Typed x k y unit-type
  bound : ∀ {i} → i < k → Typed x k (local i) unit-type
  predicate : ∀ {t} → Typed x k t unit-type → Typed x k (Q t) (sort 0)
  evidence : Typed x k d (Q (render x))
  eliminate : ∀ {A b t} →
    Typed x (suc k) A (sort 0) →
    Typed x k b (inst A point) →
    Typed x k t unit-type →
    Typed x k (elim A b t) (inst A t)
  convert : ∀ {e a b} → Typed x k e (Q a) →
    Typed x k b unit-type → Equivalent a b → Typed x k e (Q b)

-- These shape restrictions are conclusions, not declarations of
-- which motives or scrutinees may occur in the elimination rule.
data Index (k : Nat) : Expr → Set where
  leaf : Index k point
  user : Index k y
  var : ∀ {i} → i < k → Index k (local i)
  branch : ∀ {a b} → Index k a → Index k b → Index k (elim unit-type a b)

data Form (k i : Nat) : Expr → Set where
  unit : Form k i unit-type
  family : ∀ {t} → Index k t → Form k i (Q t)
  level : ∀ {j} → suc j ≤ i → Form k i (sort j)

data Class (x : Term zero) (k : Nat) (e : Expr) : Expr → Set where
  kind : ∀ {i} → Form k i e → Class x k e (sort i)
  index : Index k e → Class x k e unit-type
  payload : ∀ {t} → Index k t → (∀ ρ → x ↝ value ρ t) → Class x k e (Q t)

private
  up : Form k i e → i ≤ j → Form k j e
  up unit h = unit
  up (family a) h = family a
  up (level e) h = level (≤-trans e h)

  formed : (t : Term zero) → Index k (render t)
  formed star = leaf
  formed z = user
  formed (R a b) = branch (formed a) (formed b)

  result : ∀ ρ t → value ρ (render t) ≡ t
  result ρ star = refl
  result ρ z = refl
  result ρ (R a b) rewrite result ρ a | result ρ b = refl

  plugged : Index (suc k) a → Index k b → Index k (inst a b)
  plugged leaf h = leaf
  plugged user h = user
  plugged (var {zero} _) h = h
  plugged (var {suc i} (s≤s p)) h = var p
  plugged (branch p q) h = branch (plugged p h) (plugged q h)

  image : Index (suc k) a → ∀ ρ b →
          value ρ (inst a b) ≡ value (push (value ρ b) ρ) a
  image leaf ρ b = refl
  image user ρ b = refl
  image (var {zero} _) ρ b = refl
  image (var {suc i} _) ρ b = refl
  image (branch p q) ρ b rewrite image p ρ b | image q ρ b = refl

  -- Read the motive index as a monotone operation, even if its bound
  -- variable occurs more than once or does not occur.
  advance : Index (suc k) a → ∀ ρ t →
            value (push star ρ) a ↝ value (push t ρ) a
  advance leaf ρ t = D.cast O.same
  advance user ρ t = D.cast O.same
  advance (var {zero} _) ρ t = D.forward t
  advance (var {suc i} _) ρ t = D.cast O.same
  advance (branch p q) ρ t = D.map-R (advance p ρ t) (advance q ρ t)

  crossed : Index (suc k) a → ∀ ρ t →
            value ρ (inst a point) ↝ value ρ (inst a t)
  crossed h ρ t = D.change (sym (image h ρ point)) (sym (image h ρ t))
                           (advance h ρ (value ρ t))

  -- The level case of Form is impossible when the motive has Sort0.
  eliminate-class : Form (suc k) zero A → Class x k b (inst A point) →
                    Index k t → Class x k (elim A b t) (inst A t)
  eliminate-class unit (index h) p = index (branch h p)
  eliminate-class (family {a} h) (payload _ move) p =
    payload (plugged h p) (λ ρ → D.then-do (move ρ) (crossed h ρ _))

classify : Typed x k e A → Class x k e A
classify (universe i) = kind (level ≤-refl)
classify (raise p h) with classify p
... | kind f = kind (up f h)
classify formation = kind unit
classify intro = index leaf
classify mark = index user
classify (bound h) = index (var h)
classify (predicate h) with classify h
... | index p = kind (family p)
classify {x = x} evidence = payload (formed x)
  (λ ρ → D.cast (O.identical (sym (result ρ x))))
classify (eliminate f b t) with classify f | classify b | classify t
... | kind A | base | index scrut = eliminate-class A base scrut
classify (convert p q e) with classify p | classify q
... | payload _ move | index i = payload i (λ ρ → D.then-do (move ρ) (D.cast (e ρ)))

small : Typed x k A (sort 0) → Form k zero A
small h with classify h
... | kind f = f

indices : Typed x k e unit-type → Index k e
indices h with classify h
... | index i = i

raw : Typed x zero e (Q (render u)) → x ↝ u
raw {u = u} p with classify p
... | payload _ move = D.change refl (result _ u) (move (λ _ → star))

-- Conversely compile every abstract handoff to a raw expression.
-- General equivalent presentations of indices are allowed by convert.
checked-index : Index k e → Typed x k e unit-type
checked-index leaf = intro
checked-index user = mark
checked-index (var h) = bound h
checked-index (branch p q) = eliminate formation (checked-index p) (checked-index q)

checked-form : Form k zero A → Typed x k A (sort 0)
checked-form unit = formation
checked-form (family i) = predicate (checked-index i)

private
  encode : O.Body zero → Expr
  encode O.first = local 0
  encode O.second = point
  encode O.point = point
  encode O.neutral = y
  encode (O.rec a b) = elim unit-type (encode a) (encode b)

  admitted : ∀ A → Index 1 (encode A)
  admitted O.first = var (s≤s z≤n)
  admitted O.second = leaf
  admitted O.point = leaf
  admitted O.neutral = user
  admitted (O.rec a b) = branch (admitted a) (admitted b)

  evaluates : ∀ A t → inst (encode A) (render t) ≡ render (D.at A t)
  evaluates O.first t = refl
  evaluates O.second t = refl
  evaluates O.point t = refl
  evaluates O.neutral t = refl
  evaluates (O.rec a b) t rewrite evaluates a t | evaluates b t = refl

  judgment : a ≡ b → Typed x k e (Q a) → Typed x k e (Q b)
  judgment refl h = h

  congruent : u ≈ v → Equivalent (render u) (render v)
  congruent {u} {v} p ρ rewrite result ρ u | result ρ v = p

Delivers : Term zero → Term zero → Set
Delivers x u = Σ Expr λ e → Typed x zero e (Q (render u))

extend : u ↝ v → Delivers x u → Delivers x v
extend {v = v} (D.cast p) (e , h) = e ,
  convert h (checked-index (formed v)) (congruent p)
extend (D.use A t) (e , h) = elim (Q (encode A)) e (render t) ,
  judgment (evaluates A t)
    (eliminate (predicate (checked-index (admitted A)))
      (judgment (sym (evaluates A star)) h) (checked-index (formed t)))
extend (D.then-do p q) h = extend q (extend p h)

build : x ↝ u → Delivers x u
build h = extend h (d , evidence)

read : Delivers x u → x ↝ u
read (e , p) = raw p

decide : ∀ x u → D.Dec (Delivers x u)
decide x u with D.decide x u
... | inl p = inl (build p)
... | inr f = inr (λ h → f (read h))

-- A terminal variable and the point already distinguish direction.
go : Delivers star z
go = build (D.forward z)

no-return : ¬ (Delivers z star)
no-return h with D.prune (read {z} {star} h)
... | ()

mutual-move : Delivers x u → Delivers u x → x ≈ u
mutual-move p q = D.cycle (read p) (read q)

-- Keeping the identical raw d is stricter. With the evidence term
-- fixed, the final derivation step can only be the original input
-- or index conversion. Existence of another witness does not suffice.
private
  unchanged : Typed x k d (Q t) → ∀ ρ → x ≈ value ρ t
  unchanged {x} evidence ρ = O.identical (sym (result ρ x))
  unchanged (convert h _ eq) ρ = O.join (unchanged h ρ) (eq ρ)

fixed : Typed x zero d (Q (render u)) → x ≈ u
fixed {u = u} h = O.join (unchanged h ρ) (O.identical (result ρ u))
  where
  ρ : Env
  ρ _ = star

reuse : x ≈ u → Typed x zero d (Q (render u))
reuse {u = u} h = convert evidence (checked-index (formed u)) (congruent h)

strict : ¬ (Typed star zero d (Q y))
strict h with O.sound (fixed {star} {z} h)
... | ()
