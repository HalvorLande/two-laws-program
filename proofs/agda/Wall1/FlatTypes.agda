{-# OPTIONS --safe --without-K #-}

module Wall1.FlatTypes where

-- A small Tarski universe indexed by the number of sealed port events.
-- Syntax for public tests, types for their denotations, and proofs
-- about either live at different levels. The Agda types of judgments,
-- stages, environments, tables and certificates are external.
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.SelfContainmentGenerativity using
  (⊥; ¬_; trans; cong; subst; sym; _≤_; ≤-trans; z≤n; s≤s;
   Fin; fsuc; fzero; fin-inj-le; Iso; iso; iso-to-inj)
import Wall1.DiscreteGrowth as D
import Wall1.Founding as F

private variable
  n : Nat

data Code : Nat → Set where
  unit : Code n
  response : Code (suc n)

El : Code n → Set
El unit = F.C
El response = Bool

point : El {n} unit
point = F.point

root : (A : Code zero) → A ≡ unit
root unit = refl

initial-value : (x : El {zero} unit) → x ≡ point {zero}
initial-value F.point = refl

wk : Code n → Code (suc n)
wk unit = unit
wk response = response

embed : (A : Code n) → El A → El (wk A)
embed unit x = x
embed response x = x

keep-point : embed {n} unit (point {n}) ≡ point {suc n}
keep-point = refl

keep-code : {A B : Code n} → wk A ≡ wk B → A ≡ B
keep-code {A = unit} {unit} _ = refl
keep-code {A = response} {response} _ = refl

keep-value : (A : Code n) {x y : El A} → embed A x ≡ embed A y → x ≡ y
keep-value unit p = p
keep-value response p = p

-- A direct contextual rule. Only its supplied value is returned.
-- No section, telescope, family, or code for this rule is a new value.
use : (P : F.C → Code n) → El (P F.point) → (x : F.C) → El (P x)
use P m F.point = m

compute : (P : F.C → Code n) (m : El (P F.point)) → use P m F.point ≡ m
compute P m = refl

keep-use : (P : F.C → Code n) (m : El (P F.point)) (x : F.C) →
           embed (P x) (use P m x) ≡
           use (λ y → wk (P y)) (embed (P F.point) m) x
keep-use P m F.point = refl

test : Bool → Bool → Bool
test true true = true
test true false = false
test false true = false
test false false = true

probe : Bool → Bool → El {suc n} response
probe = test

correct : ∀ x y → test x y ≡ true → x ≡ y
correct true true refl = refl
correct false false refl = refl

complete : ∀ x y → x ≡ y → test x y ≡ true
complete true .true refl = refl
complete false .false refl = refl

keep-probe : ∀ x y → embed {suc n} response (probe {n} x y) ≡ probe {suc n} x y
keep-probe _ _ = refl

-- At any positive stage one free port answer supports four distinct
-- open Boolean expressions. A pair of arguments is an external context.
-- The two literals name the possible trial inputs of the comparator.
data Body : Set where
  input : Body
  literal : Bool → Body
  compare : Bool → Body → Body

run : Body → Bool → Bool
run input v = v
run (literal b) _ = b
run (compare b t) v = test b (run t v)

keep-run : (t : Body) (v : Bool) →
  embed {suc n} response (run t v) ≡ run t (embed {suc n} response v)
keep-run _ _ = refl

private
  size : Code n → Nat
  size unit = 1
  size response = 2

  bound : (A : Code n) → size A ≤ 2
  bound unit = s≤s z≤n
  bound response = s≤s (s≤s z≤n)

  present : (A : Code n) → Iso (El A) (Fin (size A))
  present unit = iso (λ _ → fzero) (λ _ → F.point)
    (λ { fzero → refl }) (λ { F.point → refl })
  present response = iso (λ { false → fzero ; true → fsuc fzero })
    (λ { fzero → false ; (fsuc fzero) → true })
    (λ { fzero → refl ; (fsuc fzero) → refl }) (λ { false → refl ; true → refl })

  too-many : 4 ≤ 2 → ⊥
  too-many (s≤s (s≤s ()))

  rows : Fin 4 → Body
  rows fzero = literal false
  rows (fsuc fzero) = input
  rows (fsuc (fsuc fzero)) = compare false input
  rows (fsuc (fsuc (fsuc fzero))) = literal true

  index : Bool → Bool → Fin 4
  index false false = fzero
  index false true = fsuc fzero
  index true false = fsuc (fsuc fzero)
  index true true = fsuc (fsuc (fsuc fzero))

  recover : (i : Fin 4) → index (run (rows i) false) (run (rows i) true) ≡ i
  recover fzero = refl
  recover (fsuc fzero) = refl
  recover (fsuc (fsuc fzero)) = refl
  recover (fsuc (fsuc (fsuc fzero))) = refl

  two : ∀ {a b c d} → a ≡ b → c ≡ d → index a c ≡ index b d
  two refl refl = refl

  overflow : (A : Code n) (save : Fin 4 → El A) (read : El A → Fin 4) →
             (∀ i → read (save i) ≡ i) → ⊥
  overflow A save read law = too-many (≤-trans
    (fin-inj-le (λ i → Iso.to (present A) (save i))
      (λ {i} {j} p → trans (sym (law i))
        (trans (cong read (iso-to-inj (present A) p)) (law j)))) (bound A))

-- Even weak representation of the four specified clients is impossible.
-- No eta law, extensionality, or assumption about available evaluation
-- algorithms is required.
record FunctionCode (A : Code n) : Set where
  field
    close : Body → El A
    apply : El A → Bool → Bool
    beta : ∀ t x → apply (close t) x ≡ run t x

record PairCode (A : Code n) : Set where
  field
    pack : Bool → Bool → El A
    first second : El A → Bool
    left : ∀ x y → first (pack x y) ≡ x
    right : ∀ x y → second (pack x y) ≡ y

no-functions : (A : Code n) → ¬ FunctionCode A
no-functions A c = overflow A (λ i → close (rows i)) (λ d → index (apply d false) (apply d true))
  (λ i → trans (two (beta (rows i) false) (beta (rows i) true)) (recover i))
  where open FunctionCode c

no-pairs : (A : Code n) → ¬ PairCode A
no-pairs A c = overflow A (λ i → pack (run (rows i) false) (run (rows i) true))
  (λ d → index (first d) (second d))
  (λ i → trans (two (left (run (rows i) false) (run (rows i) true))
                    (right (run (rows i) false) (run (rows i) true))) (recover i))
  where open PairCode c

-- A full small Π or Σ would represent this constant family in particular.
record Products (n : Nat) : Set where
  field
    prod : (A : Code n) → (El A → Code n) → Code n
    abstract-at : (A : Code n) (P : El A → Code n) →
                  ((x : El A) → El (P x)) → El (prod A P)
    apply-at : (A : Code n) (P : El A → Code n) →
               El (prod A P) → (x : El A) → El (P x)
    law : ∀ A P f x → apply-at A P (abstract-at A P f) x ≡ f x

record Sums (n : Nat) : Set where
  field
    sum : (A : Code n) → (El A → Code n) → Code n
    pack-at : (A : Code n) (P : El A → Code n) →
              (x : El A) → El (P x) → El (sum A P)
    unpack-at : (A : Code n) (P : El A → Code n) →
                El (sum A P) → Σ (El A) (λ x → El (P x))
    law : ∀ A P x y → unpack-at A P (pack-at A P x y) ≡ (x , y)

no-product : ¬ Products (suc n)
no-product {n} c = no-functions (prod response P) record
  { close = λ t → abstract-at response P (run t)
  ; apply = apply-at response P
  ; beta = λ t → law response P (run t) }
  where
  open Products c
  P : Bool → Code (suc n)
  P _ = response

no-sum : ¬ Sums (suc n)
no-sum {n} c = no-pairs (sum response P) record
  { pack = pack-at response P
  ; first = λ z → fst (unpack-at response P z)
  ; second = λ z → snd (unpack-at response P z)
  ; left = λ x y → cong fst (law response P x y)
  ; right = λ x y → cong snd (law response P x y) }
  where
  open Sums c
  P : Bool → Code (suc n)
  P _ = response

-- At height zero both semantic operations can reuse the point fibre.
-- This is why the cardinality obstruction starts only at a positive stage.
root-products : Products zero
Products.prod root-products unit P = P F.point
Products.abstract-at root-products unit P f = f F.point
Products.apply-at root-products unit P m F.point = m
Products.law root-products unit P f F.point = refl

root-sums : Sums zero
Sums.sum root-sums unit P = P F.point
Sums.pack-at root-sums unit P F.point m = m
Sums.unpack-at root-sums unit P m = F.point , m
Sums.law root-sums unit P F.point m = refl

-- The names of small types, and every small carrier, are discrete.
-- We use decidable finite presentations, never a global K axiom.
private
  width : Nat → Nat
  width zero = 1
  width (suc _) = 2

  names : (n : Nat) → Iso (Code n) (Fin (width n))
  names zero = iso (λ _ → fzero) (λ _ → unit)
    (λ { fzero → refl }) (λ { unit → refl })
  names (suc n) = iso (λ { unit → fzero ; response → fsuc fzero })
    (λ { fzero → unit ; (fsuc fzero) → response })
    (λ { fzero → refl ; (fsuc fzero) → refl }) (λ { unit → refl ; response → refl })

code-paths : (A B : Code n) (p q : A ≡ B) → p ≡ q
code-paths {n} = D.Discrete.paths (names n)

paths : (A : Code n) (x y : El A) (p q : x ≡ y) → p ≡ q
paths A = D.Discrete.paths (present A)

no-motion : (A : Code n) (P : El A → Set) (x : El A)
            (p : x ≡ x) (v : P x) → subst P p v ≡ v
no-motion A = D.Discrete.trivial-transport (present A)

-- A normalized action on any image cannot move a point around a base
-- loop. This says nothing about the existence of a public request to
-- realize such a motion. In particular it is not an assumed census.
record Connection {B D : Set} (η : B → D) (P : B → Set) : Set where
  field
    action : (x y : B) → η x ≡ η y → Iso (P x) (P y)
    normalized : (x : B) (v : P x) → Iso.to (action x x refl) v ≡ v

  lift : (x y : B) → η x ≡ η y → P x → Σ B P
  lift x y α v = y , Iso.to (action x y α) v

  over : ∀ x y α v → fst (lift x y α v) ≡ y
  over _ _ _ _ = refl

  hol : (x : B) → x ≡ x → P x → P x
  hol x p v = Iso.to (action x x (cong η p)) v

stationary : (A : Code n) {D : Set} {η : El A → D} {P : El A → Set}
             (c : Connection η P) (x : El A) (p : x ≡ x) (v : P x) →
             Connection.hol c x p v ≡ v
stationary A c x p v rewrite paths A x x p refl = Connection.normalized c x v

-- An external identity jet. The fields follow FixedJet in the
-- intensional setting, with explicit isomorphisms for equivalences.
-- The bundle is an Agda context and need not be a small object code.
record Jet : Set₁ where
  field
    target : Set → Set
    map : (A B : Set) → (A → B) → target A → target B
    η : (A : Set) → A → target A
    inverse : (A : Set) → target (target A) → target A
    section : (A : Set) (x : target A) → inverse A (η (target A) x) ≡ x
    retract : (A : Set) (x : target (target A)) → η (target A) (inverse A x) ≡ x
    bundle : Set → Set
    bundle-law : (A : Set) → bundle A ≡ Σ A (λ x → Σ A (λ y → η A y ≡ η A x))
    project : (A : Set) → bundle A → A
    origin : (A : Set) → A → bundle A
    project-law : (A : Set) (x : A) → project A (origin A x) ≡ x
    compat : (A : Set) → (F.C → A) → target A
    natural : (A : Set) (x : A) → compat A (λ _ → x) ≡ η A x

identity : Jet
Jet.target identity A = A
Jet.map identity _ _ f = f
Jet.η identity _ x = x
Jet.inverse identity _ x = x
Jet.section identity _ _ = refl
Jet.retract identity _ _ = refl
Jet.bundle identity A = Σ A (λ x → Σ A (λ y → y ≡ x))
Jet.bundle-law identity _ = refl
Jet.project identity _ = fst
Jet.origin identity _ x = x , x , refl
Jet.project-law identity _ _ = refl
Jet.compat identity _ f = f F.point
Jet.natural identity _ _ = refl

direct : {B : Set} (P : B → Set) → Connection (Jet.η identity B) P
Connection.action (direct P) x .x refl =
  iso (λ v → v) (λ v → v) (λ _ → refl) (λ _ → refl)
Connection.normalized (direct P) _ _ = refl

composes : {B : Set} (P : B → Set) (x y z : B) (p : x ≡ y) (q : y ≡ z) (v : P x) →
           Iso.to (Connection.action (direct P) x z (trans p q)) v ≡
           Iso.to (Connection.action (direct P) y z q)
             (Iso.to (Connection.action (direct P) x y p) v)
composes _ x .x .x refl refl _ = refl
