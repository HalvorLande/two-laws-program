{-# OPTIONS --safe --cubical --guardedness #-}

module Wall1.Horizon where

-- A relative test of a proposed structural horizon. "Public" in these
-- models means a code and all decoded maps. No inference is made from
-- this semantics to the actual list of exports at M10.
--
-- For every n ≥ 1, public n-types admit nontrivial holonomy but cannot
-- always realize arbitrary labels as transports on a common public base.
-- One formation rule on old types suffices. See Tower.Sample.with-rule
-- and without-rule. This is a capability test, without a cost judgment.
-- Crucially, the label problem is already meaningful before a particular
-- payment. See Tower.recover-pointed and Model.specialize.
open import Cubical.Foundations.Prelude hiding (empty)
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv using (_≃_; idEquiv; invEquiv; compEquiv)
open import Cubical.Foundations.Univalence using (ua; uaβ)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Empty using (⊥; isProp⊥)
open import Cubical.Data.Unit using (Unit; tt; isPropUnit)
open import Cubical.Data.Bool using (Bool; true; false; isSetBool; false≢true)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.HITs.S1.Base using (S¹; base; loop)
open import Cubical.HITs.S1.Properties using (isGroupoidS¹)
open import Cubical.HITs.Susp.Base using (Susp; north; south; merid)
import Cubical.HITs.Truncation as Tr
open import Cubical.Algebra.AbGroup.Instances.Int using (ℤAbGroup)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; 0ₖ; hLevelEM)
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure using (addIso; lUnitₖ)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (EM≃ΩEM+1)
open import Wall1.FixedJet using (Jet; reader; cover; flips)
open import Wall1.Connection using (Connection; Problem; request; descend; descend-composes)
open import Wall1.SubstitutionObjects using (module Public)
open import Wall1.PaymentCode using (module Coding)

open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Int.Properties using (0≢1-ℤ)

-- The question uses an arbitrary public index A and equivalences e a
-- between arbitrary old types. Can one small *public* base support all
-- these transports in a single family? The family is an open parameter
-- of the solution. No code for an entire universe occurs as an object.
record Realization {A X Y : Type₀} (e : A → X ≃ Y) : Type₁ where
  field
    C : Type₀
    u v : C
    edge : A → u ≡ v
    D : C → Type₀
    enter : X ≃ D u
    leave : D v ≃ Y

  execute : u ≡ v → X → Y
  execute p x = fst leave (subst D p (fst enter x))

  field
    β : (a : A) (x : X) → execute (edge a) x ≡ fst (e a) x

  -- The output base and its fibers must all be public at the same bound.
  Bounded : ℕ → Type₀
  Bounded n = isOfHLevel n C × ((z : C) → isOfHLevel n (D z))
open Realization

Answers : {A X Y : Type₀} → ℕ → (A → X ≃ Y) → Type₁
Answers n e = Σ[ w ∈ Realization e ] Bounded w n

-- Carry a realization along changes of coordinates, retaining the base,
-- family and bound. Reverse changes give the converse implication.
module Change {A X Y B U V : Type₀} {e : A → X ≃ Y} {d : B → U ≃ V}
              (i : B → A) (j : U ≃ X) (k : Y ≃ V)
              (sq : (b : B) (t : U) → fst k (fst (e (i b)) (fst j t)) ≡ fst (d b) t)
              where
  carry : Realization e → Realization d
  C (carry w) = C w
  u (carry w) = u w
  v (carry w) = v w
  edge (carry w) b = edge w (i b)
  D (carry w) = D w
  enter (carry w) = compEquiv j (enter w)
  leave (carry w) = compEquiv (leave w) k
  β (carry w) b t = cong (fst k) (β w (i b) (fst j t)) ∙ sq b t

  bounded : {n : ℕ} → Answers n e → Answers n d
  bounded (w , h) = carry w , h

-- If all small suspensions and the univalent path rule are already
-- available, this comparison requires no further operation.
module Comparison {A X Y : Type₀} (e : A → X ≃ Y) where
  family : Susp A → Type₀
  family north = X
  family south = Y
  family (merid a i) = ua (e a) i

  unrestricted : Realization e
  C unrestricted = Susp A
  u unrestricted = north
  v unrestricted = south
  edge unrestricted = merid
  D unrestricted = family
  enter unrestricted = idEquiv _
  leave unrestricted = idEquiv _
  β unrestricted a x = uaβ (e a) x

  -- All ordinary maps into old types already factor through a base
  -- at their own bound. A family-valued client can demand more.
  ordinary : (n : ℕ) (Z : Type₀) → isOfHLevel n Z →
             (Tr.hLevelTrunc n (Susp A) → Z) ≃ (Susp A → Z)
  ordinary n Z h = isoToEquiv (Tr.univTrunc n {B = Z , h})

  -- For fibers at h-level n, one more HOMOTOPY level always suffices.
  -- The small base and each fiber remain in the original object universe.
  module Limited (n : ℕ) (hX : isOfHLevel n X) (hY : isOfHLevel n Y) where
    classify : Susp A → TypeOfHLevel ℓ-zero n
    classify north = X , hX
    classify south = Y , hY
    classify (merid a i) = ua (e a) i ,
      isProp→PathP (λ j → isPropIsOfHLevel {A = ua (e a) j} n) hX hY i

    factor : Tr.hLevelTrunc (suc n) (Susp A) → TypeOfHLevel ℓ-zero n
    factor = Tr.rec {n = suc n} (isOfHLevelTypeOfHLevel n) classify

    w : Realization e
    C w = Tr.hLevelTrunc (suc n) (Susp A)
    u w = Tr.∣ north ∣
    v w = Tr.∣ south ∣
    edge w a i = Tr.∣ merid a i ∣
    D w z = fst (factor z)
    enter w = idEquiv _
    leave w = idEquiv _
    β w a x = uaβ (e a) x

    next : Answers (suc n) e
    next = w , Tr.isOfHLevelTrunc (suc n) , λ z → isOfHLevelSuc n (snd (factor z))

-- The obstruction needs no restriction on the size of the solution
-- family beyond smallness. It applies even when the labels are merely
-- recoverable from their action on a single point.
detect : {A X Y : Type₀} {e : A → X ≃ Y}
         (x : X) (tag : Y → A) → ((a : A) → tag (fst (e a) x) ≡ a) →
         (n : ℕ) (w : Realization e) → isOfHLevel (suc n) (C w) → isOfHLevel n A
detect x tag recover n w h = isOfHLevelRetract n (edge w)
  (λ p → tag (execute w p x)) (λ a → cong tag (β w a x) ∙ recover a)
  (isOfHLevelPath' n h (u w) (v w))

-- K(ℤ,n) is an external test object, never a ground type hardwired
-- into the comparison operation. Its h-level is exactly n + 2.
K : ℕ → Type₀
K n = EM ℤAbGroup n

origin : (n : ℕ) → K n
origin n = 0ₖ {G = ℤAbGroup} n

exact : (n : ℕ) → isOfHLevel (suc n) (K n) → ⊥
exact zero h = 0≢1-ℤ (h (pos 0) (pos 1))
exact (suc n) h = exact n
  (isOfHLevelRespectEquiv (suc n) (invEquiv (EM≃ΩEM+1 {G = ℤAbGroup} n))
    (isOfHLevelPath' (suc n) h (origin (suc n)) (origin (suc n))))

translations : (n : ℕ) → K n → K n ≃ K n
translations n x = isoToEquiv (addIso {G = ℤAbGroup} n x)

translate-origin : (n : ℕ) (x : K n) → fst (translations n x) (origin n) ≡ x
translate-origin n = lUnitₖ {G = ℤAbGroup} n


-- Every public level here is an h-level, never a universe level.
-- The model at bound n has all small types of h-level at most n as
-- codes, with all maps. It has Σ, Π and paths, hence substitution
-- closure, and it can already code the linked payment question.
module Model (n : ℕ) where
  bound = suc n
  Codes = TypeOfHLevel ℓ-zero bound
  open Public Codes fst
  open Coding Codes fst using (Resources; module Compile)

  actual : {A : Type₀} → Rep A → isOfHLevel bound A
  actual (c , e) = isOfHLevelRespectEquiv bound e (snd c)

  code : {A : Type₀} → isOfHLevel bound A → Rep A
  code h = (_ , h) , idEquiv _

  both : Both
  Both.total both a P p = code (isOfHLevelΣ bound (actual a) (λ x → actual (p x)))
  Both.sections both a P p = code (isOfHLevelΠ bound (λ x → actual (p x)))

  lib : Resources
  Resources.one lib = code (isProp→isOfHLevelSuc n isPropUnit)
  Resources.empty lib = code (isProp→isOfHLevelSuc n isProp⊥)
  Resources.paths lib a x y = code (isOfHLevelPath bound (actual a) x y)
  Resources.close lib = assemble both

  -- Old codes keep their decodings literally when the bound increases.
  include : Codes → TypeOfHLevel ℓ-zero (suc bound)
  include (X , h) = X , isOfHLevelSuc bound h

  preserved : (c : Codes) → fst (include c) ≡ fst c
  preserved _ = refl

  -- The request, its jet and every fiber must be available before
  -- testing a proposed continuation.
  record Available (q : Problem) : Type₀ where
    open Problem q
    field
      base-ok : isOfHLevel bound B
      jet-ok : isOfHLevel bound (Jet.F T B)
      fibers-ok : (z : B) → isOfHLevel bound (P z)

  module Client (q : Problem) (a : Available q) (paid : Problem.Payment q) where
    open Available a
    open Problem q
    open Compile.At lib q (code base-ok) (code jet-ok) (λ x → code (fibers-ok x))
      using (payment)
    payment-code : Rep Payment
    payment-code = payment

    k : Ext
    k = Payment.connection paid

    Moved : Type₀
    Moved = Σ[ w ∈ P x ] (Connection.hol k x (cong (Jet.η T B) ℓ) w ≡ w → ⊥)

    moved-ok : isOfHLevel bound Moved
    moved-ok = isOfHLevelΣ bound (fibers-ok x)
      (λ _ → isProp→isOfHLevelSuc n (isProp→ isProp⊥))

    marked : Moved
    marked = Problem.v q , Payment.nontrivial paid

    -- On this observation the new connection confers no extra action.
    old-observation : Moved ≡ (Σ[ w ∈ P x ] (subst P ℓ w ≡ w → ⊥))
    old-observation i = Σ[ w ∈ P x ] (Connection.on-base k ℓ w i ≡ w → ⊥)

  -- Two versions of the same family of questions. m bounds the solution.
  Pointed : ℕ → Type₁
  Pointed m = (A : Type₀) → isOfHLevel bound A → A →
    (X Y : Type₀) → isOfHLevel bound X → isOfHLevel bound Y →
    (e : A → X ≃ Y) → Answers m e

  Post : ℕ → Type₁
  Post m = (q : Problem) (a : Available q) (paid : Problem.Payment q) →
    (X Y : Type₀) → isOfHLevel bound X → isOfHLevel bound Y →
    (e : Client.Moved q a paid → X ≃ Y) → Answers m e

  specialize : {m : ℕ} → Pointed m → Post m
  specialize g q a paid = g _ (Client.moved-ok q a paid) (Client.marked q a paid)

  -- The request cannot fail because the labels themselves lie outside
  -- this model. Even the type of all such labelings is represented.
  labels : {A X Y : Type₀} → isOfHLevel bound X → isOfHLevel bound Y →
           Rep (A → X ≃ Y)
  labels hX hY = code (isOfHLevelΠ bound (λ _ → isOfHLevel≃ bound hX hY))

  admit : Pointed (suc bound)
  admit A hA a₀ X Y hX hY e = Comparison.Limited.next e bound hX hY

  after : Post (suc bound)
  after = specialize {m = suc bound} admit

  -- We can give a specific extension inside the next level.
  -- Adjoin ONE formation rule on OLD inputs,
  -- then close under the existing operations. The derivation of a code
  -- is metatheoretic and never supplied as a small object-level input.
  Free : Type₀ → Type₀
  Free A = Tr.hLevelTrunc (suc bound) (Susp A)

  data Generated (Enabled : Type₀) : Type₀ → Type₁ where
    old : {A : Type₀} → isOfHLevel bound A → Generated Enabled A
    adjoin : {A : Type₀} → Enabled → isOfHLevel bound A → Generated Enabled (Free A)
    rename : {A B : Type₀} → A ≃ B → Generated Enabled A → Generated Enabled B
    paths : {A : Type₀} → Generated Enabled A → (x y : A) → Generated Enabled (x ≡ y)
    total : {A : Type₀} {P : A → Type₀} → Generated Enabled A →
            ((x : A) → Generated Enabled (P x)) → Generated Enabled (Σ A P)
    sections : {A : Type₀} {P : A → Type₀} → Generated Enabled A →
               ((x : A) → Generated Enabled (P x)) → Generated Enabled ((x : A) → P x)

  -- Fold into any other collection closed under the same operations.
  -- Leastness is relative to this rule, not to the weaker existential
  -- demand for an arbitrary realization. It does not rank continuations.
  module Least {ℓ : Level} (Enabled : Type₀) (R : Type₀ → Type ℓ)
         (keep : {A : Type₀} → isOfHLevel bound A → R A)
         (make : {A : Type₀} → Enabled → isOfHLevel bound A → R (Free A))
         (change : {A B : Type₀} → A ≃ B → R A → R B)
         (path : {A : Type₀} → R A → (x y : A) → R (x ≡ y))
         (sum : {A : Type₀} {P : A → Type₀} → R A → ((x : A) → R (P x)) → R (Σ A P))
         (prod : {A : Type₀} {P : A → Type₀} → R A → ((x : A) → R (P x)) →
                 R ((x : A) → P x)) where
    fold : {A : Type₀} → Generated Enabled A → R A
    fold (old h) = keep h
    fold (adjoin a h) = make a h
    fold (rename e t) = change e (fold t)
    fold (paths t x y) = path (fold t) x y
    fold (total t p) = sum (fold t) (λ x → fold (p x))
    fold (sections t p) = prod (fold t) (λ x → fold (p x))

  -- Without the single rule every generated type was already represented.
  deleted : {A : Type₀} → Generated ⊥ A → isOfHLevel bound A
  deleted = Least.fold ⊥ (isOfHLevel bound) (λ h → h) (λ ())
    (isOfHLevelRespectEquiv bound) (isOfHLevelPath bound)
    (isOfHLevelΣ bound) (λ _ → isOfHLevelΠ bound)

  -- There is no change in universe and at most one more homotopy level.
  ceiling : {A : Type₀} → Generated Unit A → isOfHLevel (suc bound) A
  ceiling = Least.fold Unit (isOfHLevel (suc bound)) (isOfHLevelSuc bound)
    (λ _ _ → Tr.isOfHLevelTrunc (suc bound))
    (isOfHLevelRespectEquiv (suc bound)) (isOfHLevelPath (suc bound))
    (isOfHLevelΣ (suc bound)) (λ _ → isOfHLevelΠ (suc bound))

  Witness : {A X Y : Type₀} → Type₀ → (A → X ≃ Y) → Type₁
  Witness on e = Σ[ w ∈ Realization e ]
    (Generated on (C w) × ((z : C w) → Generated on (D w z)))

  -- The base uses the new rule once. Each fiber is already old.
  realize : {A X Y : Type₀} → isOfHLevel bound A →
            isOfHLevel bound X → isOfHLevel bound Y →
            (e : A → X ≃ Y) → Witness Unit e
  realize hA hX hY e = w , adjoin tt hA , λ z → old (snd (factor z))
    where open Comparison.Limited e bound hX hY

-- Test every finite positive truncation degree m = n + 1. The old
-- objects are all small m-types (h-level m + 2), including the circle.
module Tower (n : ℕ) where
  m = suc n
  level = suc (suc m)
  open Model (suc m)

  -- The map j inserts an arbitrary old type into a genuine motion test.
  -- The twist acts on the first coordinate. The connection is normalized
  -- and composes on all triangles.
  module Test (A : Type₀) (hA : isOfHLevel level A) (a₀ : A) where
    P : S¹ → Type₀
    P z = cover z × A

    k : Connection (Jet.η reader S¹) P
    k = descend (Jet.η reader S¹) (λ f → P (f tt))

    coherent : Connection.Composes k
    coherent = descend-composes (Jet.η reader S¹) (λ f → P (f tt))

    q : Problem
    q = request reader S¹ P base loop (true , a₀)

    visible : Available q
    Available.base-ok visible = isOfHLevelPlus' {n = n} 3 isGroupoidS¹
    Available.jet-ok visible = isOfHLevelΠ level (λ _ → Available.base-ok visible)
    Available.fibers-ok visible z = isOfHLevel× level (cover-ok z) hA
      where
        cover-ok : (z : S¹) → isOfHLevel level (cover z)
        cover-ok base = isOfHLevelPlus' {n = m} 2 isSetBool
        cover-ok (loop i) =
          isProp→PathP (λ j → isPropIsOfHLevel {A = cover (loop j)} level)
             (isOfHLevelPlus' {n = m} 2 isSetBool) (isOfHLevelPlus' {n = m} 2 isSetBool) i

    motion : (a : A) → Connection.hol k base (cong (Jet.η reader S¹) loop)
                (true , a) ≡ (true , a) → ⊥
    motion a eq = false≢true (sym flips ∙ cong fst (sym (Connection.on-base k loop (true , a)) ∙ eq))

    paid : Problem.Payment q
    paid = Problem.pay k (motion a₀)
    open Client q visible paid public using (Moved; moved-ok; payment-code; old-observation)

    j : A → Moved
    j a = (true , a) , motion a

    project : Moved → A
    project p = snd (fst p)

    recover : (a : A) → project (j a) ≡ a
    recover _ = refl

  -- Even restricting to ALL moved states of a paid twist cannot make
  -- this schema strictly post-transport. Arbitrary pointed indices are
  -- recovered from the paid examples. The converse is 'specialize'.
  recover-pointed : {r : ℕ} → Post r → Pointed r
  recover-pointed {r} g A h a₀ X Y hX hY e = use
    where
      open Test A h a₀
      d : Moved → X ≃ Y
      d p = e (project p)
      use : Answers r e
      use = Change.bounded {e = d} {d = e} j (idEquiv _) (idEquiv _)
              (λ b t → refl) (g q visible paid X Y hX hY d)

  -- A single pair of tests at each level suffices to witness strict
  -- marginal gain. The lower bound covers EVERY base and family meeting
  -- the computation rule, regardless of how either is presented.
  oldK : isOfHLevel level (K m)
  oldK = hLevelEM ℤAbGroup m

  too-low : (w : Realization (translations m)) → isOfHLevel level (C w) → ⊥
  too-low w h = exact m (detect (origin m) (λ z → z) (translate-origin m) (suc m) w h)

  before : Post level → ⊥
  before g = too-low (fst result) (fst (snd result))
    where
      result = recover-pointed {r = level} g (K m) oldK (origin m)
                               (K m) (K m) oldK oldK (translations m)

  -- Keep the actual successful payment and old labels fixed in both tests.
  module Sample where
    open Test (K m) oldK (origin m) public

    e : Moved → K m ≃ K m
    e p = translations m (project p)

    impossible : Answers level e → ⊥
    impossible (w , h) = too-low
      (Change.carry {e = e} {d = translations m} j (idEquiv _) (idEquiv _) (λ b t → refl) w)
      (fst h)

    possible : Answers (suc level) e
    possible = after q visible paid (K m) (K m) oldK oldK e

    without-rule : Witness ⊥ e → ⊥
    without-rule (w , c , d) = impossible (w , deleted c , λ z → deleted (d z))

    with-rule : Witness Unit e
    with-rule = realize moved-ok oldK oldK e
