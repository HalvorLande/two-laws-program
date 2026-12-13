{-# OPTIONS --safe --without-K #-}

module Wall1.SuffixSyntax where

-- Direct terms over an opaque family D. X names the Unit inputs and
-- Y the inputs of types D(δ y). Unit expressions have the grammar of
-- PointSyntax. The motives are Unit or D(A(z)), where A is ANY Unit
-- expression in the outer context extended by z. No other globals,
-- arbitrary continuation parameters, universe elimination, object
-- arrows, sums, eta, or additional equations are implicit.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.GenericSubstitutionNaturality using (cong; cong₂; cong₃; sym; trans)
open import LawV2.SelfContainmentGenerativity using (⊥)
open import Wall1.PointSyntax as U
  using (Tm; v; pt; rec; plug; _≈_; same; flip; chain; both; beta; along)

private
  variable
    X X′ X″ Y Y′ Y″ : Set

data More (X : Set) : Set where
  here : More X
  old : X → More X

Motive : Set → Set
Motive X = Tm (More X)

eval : Tm X → More X → Tm X
eval z here = z
eval z (old x) = v x

infix 8 _[_]
_[_] : Motive X → Tm X → Tm X
A [ z ] = plug (eval z) A

wk : Tm X → Motive X
wk = plug (λ x → v (old x))

drop : (t z : Tm X) → wk t [ z ] ≡ t
drop (v x) z = refl
drop pt z = refl
drop (rec b u) z = cong₂ rec (drop b z) (drop u z)

lift : (X → Tm X′) → More X → Motive X′
lift σ here = v here
lift σ (old x) = wk (σ x)

image : (σ : X → Tm X′) (A : Motive X) (z : Tm X) →
        plug (lift σ) A [ plug σ z ] ≡ plug σ (A [ z ])
image σ (v here) z = refl
image σ (v (old x)) z = drop (σ x) (plug σ z)
image σ pt z = refl
image σ (rec B C) z = cong₂ rec (image σ B z) (image σ C z)

-- A raw D-expression e receives its index t via Check δ e t. We allow
-- conversion by all Unit beta equalities, even derived open ones.
data Expr (X Y : Set) : Set where
  arg : Y → Expr X Y
  call : Motive X → Expr X Y → Tm X → Expr X Y

data Check {X Y : Set} (δ : Y → Tm X) : Expr X Y → Tm X → Set where
  input : (y : Y) → Check δ (arg y) (δ y)
  use : ∀ {b} (A : Motive X) (z : Tm X) →
        Check δ b (A [ pt ]) → Check δ (call A b z) (A [ z ])
  conv : ∀ {b i j} → Check δ b i → i ≈ j → Check δ b j

cast : ∀ {δ : Y → Tm X} {e i j} → Check δ e i → i ≡ j → Check δ e j
cast c refl = c

-- This congruence even allows untyped intermediate expressions. Thus
-- ruling out a computation in it also excludes typed beta chains.
infix 4 _≃_
data _≃_ {X Y : Set} : Expr X Y → Expr X Y → Set where
  rid : ∀ {e} → e ≃ e
  rev : ∀ {e f} → e ≃ f → f ≃ e
  via : ∀ {e f g} → e ≃ f → f ≃ g → e ≃ g
  inside : ∀ {A B b c z w} → A ≈ B → b ≃ c → z ≈ w →
           call A b z ≃ call B c w
  compute : ∀ {A b} → call A b pt ≃ b

-- Simultaneous substitution of owner and dependent inputs.
sub : (X → Tm X′) → (Y → Expr X′ Y′) → Expr X Y → Expr X′ Y′
sub σ τ (arg y) = τ y
sub σ τ (call A b z) = call (plug (lift σ) A) (sub σ τ b) (plug σ z)

module Sub (σ : X → Tm X′) (τ : Y → Expr X′ Y′) where
  typing : ∀ {δ : Y → Tm X} {δ′ : Y′ → Tm X′} →
    (∀ y → Check δ′ (τ y) (plug σ (δ y))) →
    ∀ {e t} → Check δ e t → Check δ′ (sub σ τ e) (plug σ t)
  typing ok (input y) = ok y
  typing ok (use A z p) = cast (use (plug (lift σ) A) (plug σ z)
    (cast (typing ok p) (sym (image σ A pt)))) (image σ A z)
  typing ok (conv p e) = conv (typing ok p) (along σ e)

  equation : ∀ {e f} → e ≃ f → sub σ τ e ≃ sub σ τ f
  equation rid = rid
  equation (rev e) = rev (equation e)
  equation (via e f) = via (equation e) (equation f)
  equation (inside a p z) = inside (along (lift σ) a) (equation p) (along σ z)
  equation compute = compute

-- Substitution of D by another opaque family precomposed with F.
-- This changes all motives and all occurrences in the context.
module Family {X : Set} (F : Motive X) where
  insert : Motive X → More X → Motive X
  insert A here = A
  insert A (old x) = v (old x)

  compose : (A B : Motive X) (z : Tm X) →
            plug (insert A) B [ z ] ≡ B [ A [ z ] ]
  compose A (v here) z = refl
  compose A (v (old x)) z = refl
  compose A pt z = refl
  compose A (rec B C) z = cong₂ rec (compose A B z) (compose A C z)

  change : Expr X Y → Expr X Y
  change (arg y) = arg y
  change (call A b z) = call (plug (insert A) F) (change b) z

  typing : ∀ {δ : Y → Tm X} {e t} → Check δ e t →
           Check (λ y → F [ δ y ]) (change e) (F [ t ])
  typing (input y) = input y
  typing (use A z p) = cast (use (plug (insert A) F) z
    (cast (typing p) (sym (compose A F pt)))) (compose A F z)
  typing (conv {i = i} {j = j} p eq) = conv (typing p) (U.respect eq′ F)
    where
    eq′ : ∀ a → eval i a ≈ eval j a
    eq′ here = eq
    eq′ (old _) = same

  equation : {e f : Expr X Y} → e ≃ f → change e ≃ change f
  equation rid = rid
  equation (rev e) = rev (equation e)
  equation (via e f) = via (equation e) (equation f)
  equation (inside {A} {B} a p z) = inside (U.respect eq′ F) (equation p) z
    where
    eq′ : ∀ x → insert A x ≈ insert B x
    eq′ here = a
    eq′ (old _) = same
  equation compute = compute

-- With D specialized to constant Unit, every application just becomes
-- an ordinary Unit expression. The special case adds no new Unit terms.
forget : (Y → Tm X) → Expr X Y → Tm X
forget f (arg y) = f y
forget f (call A b z) = rec (forget f b) z

forget-eq : (g : Y → Tm X) {e f : Expr X Y} → e ≃ f → forget g e ≈ forget g f
forget-eq g rid = same
forget-eq g (rev p) = flip (forget-eq g p)
forget-eq g (via p q) = chain (forget-eq g p) (forget-eq g q)
forget-eq g (inside a p z) = both (forget-eq g p) z
forget-eq g compute = beta _

-- Every payload comes from a particular input. Both computation and
-- changes of representatives preserve it. A substitution looks up its
-- image. It can merge two origins only by actually identifying inputs.
source : Expr X Y → Y
source (arg y) = y
source (call A b z) = source b

source-eq : {e f : Expr X Y} → e ≃ f → source e ≡ source f
source-eq rid = refl
source-eq (rev p) = sym (source-eq p)
source-eq (via p q) = trans (source-eq p) (source-eq q)
source-eq (inside a p z) = source-eq p
source-eq compute = refl

source-sub : (σ : X → Tm X′) (τ : Y → Expr X′ Y′) (e : Expr X Y) →
             source (sub σ τ e) ≡ source (τ (source e))
source-sub σ τ (arg y) = refl
source-sub σ τ (call A b z) = source-sub σ τ b

-- Under the constructor substitution the dependent inputs are still
-- different variables. Every expression computes to its own source.
close : X → Tm ⊥
close _ = pt

restrict : Expr X Y → Expr ⊥ Y
restrict = sub close arg

restrict-type : ∀ {δ : Y → Tm X} {e t} → Check δ e t →
                Check (λ _ → pt) (restrict e) pt
restrict-type {δ = δ} {t = t} c =
  conv (Sub.typing close arg
         (λ y → conv (input y) (flip (U.Probe.closed (plug close (δ y))))) c)
       (U.Probe.closed (plug close t))

reduce : (e : Expr X Y) → restrict e ≃ arg (source e)
reduce (arg y) = rid
reduce (call A b z) = via (inside same (reduce b) (U.Probe.closed (plug close z))) compute

recover : (e : Expr X Y) (y : Y) → restrict e ≃ arg y → source e ≡ y
recover e y eq = source-eq (via (rev (reduce e)) eq)

-- Which sources can actually occur at a prescribed result type?
-- The leftmost leaf follows the seed of every Unit elimination.
leaf : Tm X → Tm X
leaf (v x) = v x
leaf pt = pt
leaf (rec b z) = leaf b

leaf-eq : ∀ {s t : Tm X} → s ≈ t → leaf s ≡ leaf t
leaf-eq same = refl
leaf-eq (flip p) = sym (leaf-eq p)
leaf-eq (chain p q) = trans (leaf-eq p) (leaf-eq q)
leaf-eq (both p q) = leaf-eq p
leaf-eq (beta b) = refl

-- The source leaf is either the point or the result leaf. The key
-- case is a motive with the formal argument in its leftmost position.
data Feeds {X : Set} : Tm X → Tm X → Set where
  starts : ∀ {t} → Feeds pt t
  stays : ∀ {t} → Feeds t t

link : ∀ {s t u : Tm X} → Feeds s t → Feeds t u → Feeds s u
link starts q = starts
link stays q = q

step : (A : Motive X) (z : Tm X) → Feeds (leaf (A [ pt ])) (leaf (A [ z ]))
step (v here) z = starts
step (v (old x)) z = stays
step pt z = starts
step (rec B C) z = step B z

lineage : ∀ {δ : Y → Tm X} {e t} → Check δ e t →
          Feeds (leaf (δ (source e))) (leaf t)
lineage (input y) = stays
lineage (use A z p) = link (lineage p) (step A z)
lineage (conv p eq) rewrite sym (leaf-eq eq) = lineage p

-- A computation prescribing y at the point. Inputs can also include
-- other, unused owners, which are all set to the point in this test.
record Lift (δ : Y → Tm X) (y : Y) (t : Tm X) : Set where
  constructor lift-to
  field
    body : Expr X Y
    valid : Check δ body t
    law : restrict body ≃ arg y

module Variable {X Y : Set} (δ : Y → Tm X) (y : Y) (x : X) (eq : δ y ≈ v x) where
  where-from : ∀ {e t} → Check δ e t → source e ≡ y → leaf t ≡ v x
  where-from {e} p q = finish (lineage p)
    (trans (cong (λ k → leaf (δ k)) q) (leaf-eq eq))
    where
    finish : ∀ {s t : Tm X} → Feeds s t → s ≡ v x → t ≡ v x
    finish starts ()
    finish stays r = r

  necessary : ∀ {t} → Lift δ y t → leaf t ≡ v x
  necessary (lift-to e p q) = where-from p (recover e y q)

  -- If t is rec a z, the motive u |-> D(rec a u) takes an earlier
  -- answer of type D(a) by constructor conversion, then extends to t.
  extend : (a z : Tm X) → Lift δ y a → Lift δ y (rec a z)
  extend a z (lift-to e p q) = lift-to (call A e z)
    (cast (use A z (cast (conv p (flip (beta a))) (sym (at pt)))) (at z))
    (via (inside same q (U.Probe.closed (plug close z))) compute)
    where
    A : Motive X
    A = rec (wk a) (v here)

    at : (u : Tm X) → A [ u ] ≡ rec a u
    at u = cong (λ s → rec s u) (drop a u)

  sufficient : (t : Tm X) → leaf t ≡ v x → Lift δ y t
  sufficient (v u) p = lift-to (arg y) (cast (conv (input y) eq) (sym p)) rid
  sufficient pt ()
  sufficient (rec a z) p = extend a z (sufficient a p)

-- The constructor slot can supply every requested index. This is the
-- old registered use, with its prescribed constructor computation.
earlier : (δ : Y → Tm X) (y : Y) → δ y ≈ pt → (t : Tm X) → Lift δ y t
earlier δ y eq t = lift-to (call (v here) (arg y) t)
  (use (v here) t (conv (input y) eq))
  (via (inside same rid (U.Probe.closed (plug close t))) compute)

-- Independent seed and trailing input. No decidable equality on the
-- set of owner names is required.
data Slot : Set where
  seed late : Slot

module Client {X : Set} (x : X) where
  δ : Slot → Tm X
  δ seed = pt
  δ late = v x

  module Late = Variable δ late x same

  -- Exact successes and failures. The target rec x z still works.
  use-late : (z : Tm X) → Lift δ late (rec (v x) z)
  use-late z = Late.sufficient _ refl

  no-return : Lift δ late pt → ⊥
  no-return p with Late.necessary p
  ... | ()

  no-wrapped : (z : Tm X) → Lift δ late (U.h z) → ⊥
  no-wrapped z p with Late.necessary p
  ... | ()

  -- Every term at the old point computes to the seed, even allowing
  -- any number of positive uses in either the index or the data.
  from-seed : ∀ {e} → Check δ e pt → source e ≡ seed
  from-seed {e} c with source e in eq
  ... | seed = refl
  ... | late with Late.where-from c eq
  ...   | ()

  only-seed : ∀ {e} → Check δ e pt → restrict e ≃ arg seed
  only-seed {e} c rewrite sym (from-seed c) = reduce e

  -- Any substitution preserving distinct origins keeps the obstruction.
  -- In particular x can be specialized alone with other owners still
  -- open. Identifying d with b would forfeit this test.
  distinct : (σ : X → Tm X′) (τ : Slot → Expr X′ Y′) →
    (source (τ seed) ≡ source (τ late) → ⊥) →
    ∀ {e} → Check δ e pt → sub σ τ e ≃ τ late → ⊥
  distinct σ τ apart {e} c q = apart (trans (cong (λ j → source (τ j)) (sym (from-seed c)))
    (trans (sym (source-sub σ τ e)) (source-eq q)))

-- Connect the direct fragment to the production raw syntax. The
-- contextual family and its binders are compiled as applications and
-- lambda terms here only. This proves substitution of the literal use
-- and linked computation, not reflection of arbitrary backend equality.
import LawV2.GenericSubstitutionNaturality as K
import Wall1.SealedSubstitution as S
open import Agda.Builtin.Nat using (Nat)

module Backend (head : Nat) where
  module Rule = S.UnitRule head
  module Unit = U.Backend head
  open K using (KTm; k-var; k-app; k-lam; k-unit-ty; k-unit; free; bound)

  data Name (X Y : Set) : Set where
    family : Name X Y
    owner : X → Name X Y
    data-slot : Y → Name X Y

  index : (X → Y) → Tm X → KTm Y
  index ρ (v x) = k-var (ρ x)
  index ρ pt = k-unit
  index ρ (rec b z) = Unit.call (index ρ b) (index ρ z)

  under : More X → K.Lift (Name X Y)
  under here = bound
  under (old x) = free (owner x)

  pack : Motive X → KTm (Name X Y)
  pack A = k-lam k-unit-ty (k-app (k-var (free family)) (index under A))

  send : Expr X Y → KTm (Name X Y)
  send (arg y) = k-var (data-slot y)
  send (call A b z) = k-app (Rule.filler (pack A) (send b)) (index owner z)

  contract : (A : Motive X) (e : Expr X Y) →
    Rule.beta (pack A) (send e) ≡
    K.eq-contract (send (call A e pt)) (send e) (k-app (pack A) k-unit)
  contract A e = refl

  forms : (σ : X → Tm X′) (τ : Y → Expr X′ Y′) →
          K.Sub (Name X Y) (Name X′ Y′)
  forms σ τ family = k-var family
  forms σ τ (owner x) = index owner (σ x)
  forms σ τ (data-slot y) = send (τ y)

  indices : (ρ : X → Y) (ρ′ : X′ → Y′) (θ : K.Sub Y Y′)
            (σ : X → Tm X′) → (∀ x → θ (ρ x) ≡ index ρ′ (σ x)) →
            (z : Tm X) → K.subst θ (index ρ z) ≡ index ρ′ (plug σ z)
  indices ρ ρ′ θ σ ok (v x) = ok x
  indices ρ ρ′ θ σ ok pt = refl
  indices ρ ρ′ θ σ ok (rec b z) =
    cong₂ Unit.call (indices ρ ρ′ θ σ ok b) (indices ρ ρ′ θ σ ok z)

  shift : (z : Tm X) →
          K.rename free (index (owner {Y = Y}) z) ≡ index under (wk z)
  shift (v x) = refl
  shift pt = refl
  shift (rec b z) = cong₂ Unit.call (shift b) (shift z)

  module Image (σ : X → Tm X′) (τ : Y → Expr X′ Y′) where
    θ = forms σ τ

    binder : (x : More X) → K.lift-sub θ (under x) ≡ index under (lift σ x)
    binder here = refl
    binder (old x) = shift (σ x)

    motive : (A : Motive X) → K.subst θ (pack A) ≡ pack (plug (lift σ) A)
    motive A = cong (λ t → k-lam k-unit-ty (k-app (k-var (free family)) t))
      (indices under under (K.lift-sub θ) (lift σ) binder A)

    term : (e : Expr X Y) → K.subst θ (send e) ≡ send (sub σ τ e)
    term (arg y) = refl
    term (call A e z) = cong₂ k-app (cong₂ Rule.filler (motive A) (term e))
      (indices owner owner θ σ (λ _ → refl) z)

    linked : (A : Motive X) (e : Expr X Y) →
      K.reindex-discharge θ (Rule.linked (pack A) (send e)) ≡
      Rule.linked (pack (plug (lift σ) A)) (send (sub σ τ e))
    linked A e = trans (Rule.remains-linked θ (pack A) (send e))
      (cong₂ Rule.linked (motive A) (term e))

