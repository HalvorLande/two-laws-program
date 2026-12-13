{-# OPTIONS --safe --without-K #-}

module Wall1.PointSyntax where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc)
import LawV2.GenericSubstitutionNaturality as K
open import Agda.Builtin.Unit using (⊤; tt)
open import LawV2.SelfContainmentGenerativity using (⊥; sym; trans; cong)

private
  variable X Y Z : Set

-- The single-sort fragment. Every variable and term has type Unit.
-- rec b z is r(const Unit,b,z), with both b and z arbitrary old terms.
-- The laws below compare public outputs, not evidence or declaration IDs.
data Tm (X : Set) : Set where
  v : X → Tm X
  pt : Tm X
  rec : Tm X → Tm X → Tm X

h : Tm X → Tm X
h = rec pt

plug : (X → Tm Y) → Tm X → Tm Y
plug σ (v x) = σ x
plug σ pt = pt
plug σ (rec b z) = rec (plug σ b) (plug σ z)

compose : (σ : X → Tm Y) (τ : Y → Tm Z) (t : Tm X) →
  plug τ (plug σ t) ≡ plug (λ x → plug τ (σ x)) t
compose σ τ (v x) = refl
compose σ τ pt = refl
compose σ τ (rec b z) rewrite compose σ τ b | compose σ τ z = refl

-- Instantiation and changing premises are admissible. No eta rule or
-- equality reflection is silently put into this generated congruence.
infix 4 _≈_
data _≈_ {X : Set} : Tm X → Tm X → Set where
  same : ∀ {t} → t ≈ t
  flip : ∀ {t u} → t ≈ u → u ≈ t
  chain : ∀ {t u w} → t ≈ u → u ≈ w → t ≈ w
  both : ∀ {b b′ z z′} → b ≈ b′ → z ≈ z′ → rec b z ≈ rec b′ z′
  beta : ∀ b → rec b pt ≈ b

along : (σ : X → Tm Y) {s t : Tm X} → s ≈ t → plug σ s ≈ plug σ t
along σ same = same
along σ (flip p) = flip (along σ p)
along σ (chain p q) = chain (along σ p) (along σ q)
along σ (both p q) = both (along σ p) (along σ q)
along σ (beta b) = beta (plug σ b)

respect : {σ τ : X → Tm Y} → (∀ x → σ x ≈ τ x) →
          (t : Tm X) → plug σ t ≈ plug τ t
respect eq (v x) = eq x
respect eq pt = same
respect eq (rec b z) = both (respect eq b) (respect eq z)

step : Tm X → Tm X → Tm X
step b pt = b
step b (v x) = rec b (v x)
step b (rec c z) = rec b (rec c z)

nf : Tm X → Tm X
nf (v x) = v x
nf pt = pt
nf (rec b z) = step (nf b) (nf z)

reduce : (b z : Tm X) → rec b z ≈ step b z
reduce b pt = beta b
reduce b (v x) = same
reduce b (rec c z) = same

normalize : (t : Tm X) → t ≈ nf t
normalize (v x) = same
normalize pt = same
normalize (rec b z) = chain (both (normalize b) (normalize z)) (reduce (nf b) (nf z))

sound : {s t : Tm X} → s ≈ t → nf s ≡ nf t
sound same = refl
sound (flip p) = sym (sound p)
sound (chain p q) = trans (sound p) (sound q)
sound (both p q) rewrite sound p | sound q = refl
sound (beta _) = refl

complete : {s t : Tm X} → nf s ≡ nf t → s ≈ t
complete {s = s} {t} eq = chain (normalize s) (join eq (flip (normalize t)))
  where
  join : {u w z : Tm _} → u ≡ w → w ≈ z → u ≈ z
  join refl q = q

stable : (σ : X → Tm Y) (t : Tm X) →
         nf (plug σ t) ≡ nf (plug (λ x → nf (σ x)) (nf t))
stable σ t = sound (chain (along σ (normalize t))
                         (respect (λ x → normalize (σ x)) (nf t)))

-- Even the comparison with the argument itself cannot be proved at
-- a non-point normal form. The two comparisons are separately admissible
-- tests for old beta-equality to the point, not interderivable axioms.
module Probe where
  private
    at-point : (z : Tm X) → step pt z ≡ pt → z ≡ pt
    at-point (v x) ()
    at-point pt e = refl
    at-point (rec b z) ()

    fixed : (z : Tm X) → step pt z ≡ z → z ≡ pt
    fixed (v x) ()
    fixed pt e = refl
    fixed (rec b z) ()

  from-constant : (t : Tm X) → h t ≈ pt → t ≈ pt
  from-constant t p = complete (at-point (nf t) (sound p))

  from-variable : (t : Tm X) → h t ≈ t → t ≈ pt
  from-variable t p = complete (fixed (nf t) (sound p))

  to-constant : {t : Tm X} → t ≈ pt → h t ≈ pt
  to-constant p = chain (both same p) (beta pt)

  to-variable : {t : Tm X} → t ≈ pt → h t ≈ t
  to-variable p = chain (to-constant p) (flip p)

  distinct : (x : X) → v x ≈ pt → ⊥
  distinct x p with sound p
  ... | ()

  not-constant : (x : X) → h (v x) ≈ pt → ⊥
  not-constant x p = distinct x (from-constant (v x) p)

  not-variable : (x : X) → h (v x) ≈ v x → ⊥
  not-variable x p = distinct x (from-variable (v x) p)

  -- Every closed substitution collapses all three programs, even
  -- though taking all closed substitutions does not detect open equality.
  closed : (t : Tm ⊥) → t ≈ pt
  closed (v ())
  closed pt = same
  closed (rec b z) = chain (both (closed b) (closed z)) (beta pt)

  tower : Nat → Tm X → Tm X
  tower zero t = t
  tower (suc n) t = h (tower n t)

  each-point : (n : Nat) (t : Tm X) → t ≈ pt → tower n t ≈ pt
  each-point zero t e = e
  each-point (suc n) t e = to-constant (each-point n t e)

  normal : (n : Nat) (x : X) → nf (tower n (v x)) ≡ tower n (v x)
  normal zero x = refl
  normal (suc zero) x = refl
  normal (suc (suc n)) x rewrite normal (suc n) x = refl

  different : (m n : Nat) (x : X) → tower m (v x) ≡ tower n (v x) → m ≡ n
  different zero zero x p = refl
  different zero (suc _) x ()
  different (suc _) zero x ()
  different (suc m) (suc n) x p = cong suc (different m n x (undress p))
    where
    undress : ∀ {a b : Tm _} → h a ≡ h b → a ≡ b
    undress refl = refl

  count : (m n : Nat) (x : X) → tower m (v x) ≈ tower n (v x) → m ≡ n
  count m n x p = different m n x
    (trans (sym (normal m x)) (trans (sound p) (normal n x)))

-- An external family interpretation, independent of the normalizer.
-- Codes include two default elements. All functions to these codes
-- are allowed as small families, including genuinely varying fibers.
-- The marks live in the model. No language operation selects arbitrary
-- defaults. There is no small code here for every metatheoretic family.
module Display where
  data U : Set where
    star i j : U

  record Code : Set₁ where
    constructor marked
    field
      El : Set
      at-i at-j : El
  open Code public

  -- The three possible implementations of the constant-motive test
  -- arise by varying only the marks on the owner code.
  data Form : Set where
    fixed varying neither : Form

  owner : Form → Code
  owner fixed = marked U star star
  owner varying = marked U i j
  owner neither = marked U j i

  as-U : (m : Form) → El (owner m) ≡ U
  as-U fixed = refl
  as-U varying = refl
  as-U neither = refl

  Family = U → Code
  fill : (P : Family) → El (P star) → (x : U) → El (P x)
  fill P b star = b
  fill P b i = at-i (P i)
  fill P b j = at-j (P j)

  constructor-beta : (P : Family) (b : El (P star)) → fill P b star ≡ b
  constructor-beta P b = refl

  -- Arbitrary substitutions of the environment. The codomain varies
  -- with both the reindexed family and the new scrutinee.
  module Context {ℓ} {Γ : Set ℓ} (P : Γ → Family)
                 (b : (g : Γ) → El (P g star)) (x : Γ → U) where
    output : (g : Γ) → El (P g (x g))
    output g = fill (P g) (b g) (x g)

    reindex : ∀ {ℓ′} {Δ : Set ℓ′} (σ : Δ → Γ) (d : Δ) →
      output (σ d) ≡ fill (P (σ d)) (b (σ d)) (x (σ d))
    reindex σ d = refl

    replace : ∀ {ℓ′} (g : Γ) (F : El (P g star) → Set ℓ′) →
              F (fill (P g) (b g) star) → F (b g)
    replace g F d = d

  -- Every map preserving the designated elements carries the action.
  -- Forgetting the marks and demanding all maps would change the problem.
  change : (P Q : Family) (f : (x : U) → El (P x) → El (Q x)) →
    f i (at-i (P i)) ≡ at-i (Q i) → f j (at-j (P j)) ≡ at-j (Q j) →
    (b : El (P star)) (x : U) → f x (fill P b x) ≡ fill Q (f star b) x
  change P Q f l r b star = refl
  change P Q f l r b i = l
  change P Q f l r b j = r

  -- One allowed genuinely dependent output test.
  V : Family
  V star = marked ⊤ tt tt
  V i = marked U i j
  V j = marked U star star

  test : fill V tt i ≡ i
  test = refl

  constant : Form → U → U → U
  constant fixed = fill (λ _ → owner fixed)
  constant varying = fill (λ _ → owner varying)
  constant neither = fill (λ _ → owner neither)

  compute : (m : Form) (b : U) → constant m b star ≡ b
  compute fixed b = refl
  compute varying b = refl
  compute neither b = refl

  run : Form → (X → U) → Tm X → U
  run m ρ (v x) = ρ x
  run m ρ pt = star
  run m ρ (rec b z) = constant m (run m ρ b) (run m ρ z)

  apply : (m : Form) (σ : X → Tm Y) (ρ : Y → U) (t : Tm X) →
    run m ρ (plug σ t) ≡ run m (λ x → run m ρ (σ x)) t
  apply m σ ρ (v x) = refl
  apply m σ ρ pt = refl
  apply m σ ρ (rec b z) rewrite apply m σ ρ b | apply m σ ρ z = refl

  validates : (m : Form) (ρ : X → U) {s t : Tm X} →
              s ≈ t → run m ρ s ≡ run m ρ t
  validates m ρ same = refl
  validates m ρ (flip p) = sym (validates m ρ p)
  validates m ρ (chain p q) = trans (validates m ρ p) (validates m ρ q)
  validates m ρ (both p q) rewrite validates m ρ p | validates m ρ q = refl
  validates m ρ (beta b) = compute m (run m ρ b)

  Fixed : Form → Set
  Fixed m = (x : U) → constant m star x ≡ star

  Varying : Form → Set
  Varying m = (x : U) → constant m star x ≡ x

  keeps-first : Fixed fixed
  keeps-first star = refl
  keeps-first i = refl
  keeps-first j = refl

  loses-second : Varying fixed → ⊥
  loses-second e with e i
  ... | ()

  keeps-second : Varying varying
  keeps-second star = refl
  keeps-second i = refl
  keeps-second j = refl

  loses-first : Fixed varying → ⊥
  loses-first e with e i
  ... | ()

  loses-both : Fixed neither → ⊥
  loses-both e with e i
  ... | ()

  also-loses-second : Varying neither → ⊥
  also-loses-second e with e i
  ... | ()

-- Ask what happens if exactly one, or both, of the open rules is
-- declared. Close under ALL substitutions (including fresh variables),
-- old equalities, and arbitrary rec contexts. The two additions are
-- independent even with this substitution constructor.
module Extend where
  open Display
  data Menu : Set where
    first second joint : Menu

  data HasFixed : Menu → Set where
    one : HasFixed first
    left : HasFixed joint

  data HasVarying : Menu → Set where
    two : HasVarying second
    right : HasVarying joint

  data D (p : Menu) : ∀ {V : Set} → Tm V → Tm V → Set₁ where
    old : ∀ {s t : Tm X} → s ≈ t → D p s t
    reverse : ∀ {s t : Tm X} → D p s t → D p t s
    via : ∀ {s t u : Tm X} → D p s t → D p t u → D p s u
    inside : ∀ {b c x y : Tm X} → D p b c → D p x y → D p (rec b x) (rec c y)
    map : (σ : X → Tm Y) {s t : Tm X} → D p s t → D p (plug σ s) (plug σ t)
    fix : HasFixed p → (x : X) → D p (h (v x)) pt
    vary : HasVarying p → (x : X) → D p (h (v x)) (v x)

  module In (p : Menu) (m : Form)
            (F : HasFixed p → Fixed m) (G : HasVarying p → Varying m) where
    valid : (ρ : X → U) {s t : Tm X} → D p s t → run m ρ s ≡ run m ρ t
    valid ρ (old e) = validates m ρ e
    valid ρ (reverse d) = sym (valid ρ d)
    valid ρ (via d e) = trans (valid ρ d) (valid ρ e)
    valid ρ (inside d e) rewrite valid ρ d | valid ρ e = refl
    valid ρ (map σ {s} {t} d) = trans (apply m σ ρ s)
      (trans (valid (λ x → run m ρ (σ x)) d) (sym (apply m σ ρ t)))
    valid ρ (fix f x) = F f (ρ x)
    valid ρ (vary g x) = G g (ρ x)

    not-eta : (x : X) → D p (v x) pt → ⊥
    not-eta x d with valid (λ _ → i) d
    ... | ()

  module First = In first fixed (λ _ → keeps-first) (λ ())
  module Second = In second varying (λ ()) (λ _ → keeps-second)

  first-insufficient : (x : X) → D first (h (v x)) (v x) → ⊥
  first-insufficient x e = First.not-eta x (via (reverse e) (fix one x))

  second-insufficient : (x : X) → D second (h (v x)) pt → ⊥
  second-insufficient x e = Second.not-eta x (via (reverse (vary two x)) e)

  -- The joint extension identifies all outputs in this single sort.
  point : (t : Tm X) → D joint t pt
  point t = map (λ _ → t) (via (reverse (vary right tt)) (fix left tt))

  collapse : (u w : Tm X) → D joint u w
  collapse u w = via (point u) (reverse (point w))

-- The constant motive is a contextual family, written as a lambda
-- only by the backend. Translation is injective and respects plug.
-- Its beta instances are literally the specified raw contract.
-- Reflection through an arbitrary backend conversion is not asserted.
module Backend (head : Nat) where
  import Wall1.SealedSubstitution as S
  module Rule = S.UnitRule head
  open K using (KTm; k-unit; k-unit-ty; k-var; k-lam; k-app)

  motive : KTm X
  motive = k-lam k-unit-ty k-unit-ty

  call : KTm X → KTm X → KTm X
  call b z = k-app (Rule.filler motive b) z

  send : Tm X → KTm X
  send (v x) = k-var x
  send pt = k-unit
  send (rec b z) = call (send b) (send z)

  natural : (σ : X → Tm Y) (t : Tm X) →
    K.subst (λ x → send (σ x)) (send t) ≡ send (plug σ t)
  natural σ (v x) = refl
  natural σ pt = refl
  natural σ (rec b z) = K.cong₂ call (natural σ b) (natural σ z)

  contract : (b : Tm X) → Rule.beta motive (send b) ≡
    K.eq-contract (send (rec b pt)) (send b) (k-app motive k-unit)
  contract b = refl

  private
    extract : KTm X → Tm X
    extract (k-var x) = v x
    extract (k-app (k-app (k-app (K.k-global _) _) b) z) =
      rec (extract b) (extract z)
    extract _ = pt

    inverse : (t : Tm X) → extract (send t) ≡ t
    inverse (v x) = refl
    inverse pt = refl
    inverse (rec b z) = K.cong₂ rec (inverse b) (inverse z)

  injective : (s t : Tm X) → send s ≡ send t → s ≡ t
  injective s t p = trans (sym (inverse s)) (trans (cong extract p) (inverse t))

  -- Any backend relation on these images containing the original beta
  -- schema and closed under the congruence carries every old proof.
  module Lift {V : Set} (_∼_ : KTm V → KTm V → Set)
              (r : ∀ t → send t ∼ send t)
              (s : ∀ {t u} → t ∼ u → u ∼ t)
              (c : ∀ {t u w} → t ∼ u → u ∼ w → t ∼ w)
              (congr : ∀ b b′ z z′ → send b ∼ send b′ → send z ∼ send z′ →
                 send (rec b z) ∼ send (rec b′ z′))
              (admit : ∀ b → K.EqContract.lhs (Rule.beta motive (send b)) ∼
                             K.EqContract.rhs (Rule.beta motive (send b))) where
    forward : ∀ {t u : Tm V} → t ≈ u → send t ∼ send u
    forward {t} same = r t
    forward (flip p) = s (forward p)
    forward (chain p q) = c (forward p) (forward q)
    forward (both {b} {b′} {z} {z′} p q) = congr b b′ z z′ (forward p) (forward q)
    forward (beta b) = admit b

