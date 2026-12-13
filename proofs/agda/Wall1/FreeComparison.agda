{-# OPTIONS --safe --cubical --guardedness #-}

module Wall1.FreeComparison where

-- Conditional path introduction. V, E and the two endpoint maps are
-- old data. The obligation to internalize each comparison as transport
-- is a separate hypothesis. C lives at the same level as V and E.
-- Existing paths in these types are respected. No further relations
-- (composition, identity, etc.) on the generators are stipulated here.
open import Cubical.Foundations.Prelude hiding (fill)
open import Cubical.Foundations.Equiv
  using (_≃_; idEquiv; compEquiv; invEquiv; invEq; secEq; retEq; equivΠCod; fiber; isEquiv)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Foundations.HLevels using (isOfHLevelRespectEquiv)
open import Cubical.Foundations.Univalence using (ua; uaβ; univalence)
open import Cubical.Foundations.Transport using (substComposite; substSubst⁻)
open import Cubical.Data.Sigma.Properties using (Σ-cong-equiv-snd)
open import Cubical.Data.Unit using (Unit; tt; isSetUnit)
open import Cubical.Data.Bool using (Bool; true; false; notEquiv; false≢true; true≢false; _≟_)
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Relation.Nullary.Base using (Dec; yes; no)
open import Cubical.HITs.Susp.Base using (Susp; north; south; merid; S¹≃SuspBool)
open import Cubical.HITs.S1.Base using (S¹)

-- Finite search with witnesses. Repetitions and order affect which
-- counterexample is returned but cannot change success into failure.
module Search where
  Member : {X : Type₀} → X → List X → Type₀
  Member x [] = ⊥
  Member x (y ∷ ys) = (y ≡ x) ⊎ Member x ys

  Exhaustion : Type₀ → Type₀
  Exhaustion X = Σ[ xs ∈ List X ] ((x : X) → Member x xs)

  run : {X : Type₀} (xs : Exhaustion X) (Y N : X → Type₀) →
        ((x : X) → Y x ⊎ N x) → ((x : X) → Y x) ⊎ Σ X N
  run {X} (xs , covers) Y N decide = finish (scan xs)
    where
    All : List X → Type₀
    All ys = (x : X) → Member x ys → Y x

    scan : (ys : List X) → All ys ⊎ Σ X N
    scan [] = inl (λ x ())
    scan (y ∷ ys) with decide y
    ... | inr bad = inr (y , bad)
    ... | inl ok with scan ys
    ...   | inr bad = inr bad
    ...   | inl rest = inl (λ { x (inl p) → subst Y p ok ; x (inr m) → rest x m })

    finish : All xs ⊎ Σ X N → ((x : X) → Y x) ⊎ Σ X N
    finish (inl ok) = inl (λ x → ok x (covers x))
    finish (inr bad) = inr bad

module Graph {V E : Type₀} (s t : E → V) where
  -- Ordinary inductive finite zigzags, available before any path
  -- completion. The test for a set solution will use just these.
  data Walk (r : V) : V → Type₀ where
    start : Walk r r
    forward : (e : E) → Walk r (s e) → Walk r (t e)
    backward : (e : E) → Walk r (t e) → Walk r (s e)

  module Replay {B : Type₀} (p : V → B) (q : (e : E) → p (s e) ≡ p (t e)) where
    path : {r v : V} → Walk r v → p r ≡ p v
    path start = refl
    path (forward e w) = path w ∙ q e
    path (backward e w) = path w ∙ sym (q e)

  data C : Type₀ where
    keep : V → C
    link : (e : E) → keep (s e) ≡ keep (t e)

  -- For fixed vertex values AND specified path data on every edge,
  -- the entire space of compatible extensions is contractible.
  module Universal {ℓ} (M : C → Type ℓ) where
    Boundary : Type ℓ
    Boundary = Σ[ f ∈ ((v : V) → M (keep v)) ]
               ((e : E) → PathP (λ i → M (link e i)) (f (s e)) (f (t e)))

    restrict : ((x : C) → M x) → Boundary
    restrict h = (λ v → h (keep v)) , (λ e → cong h (link e))

    fill : Boundary → (x : C) → M x
    fill (f , g) (keep v) = f v
    fill (f , g) (link e i) = g e i

    recover : (h : (x : C) → M x) → fill (restrict h) ≡ h
    recover h = funExt pointwise
      where
      pointwise : (x : C) → fill (restrict h) x ≡ h x
      pointwise (keep v) = refl
      pointwise (link e i) = refl

    universal : ((x : C) → M x) ≃ Boundary
    universal = isoToEquiv (iso restrict fill (λ _ → refl) recover)

    unique : (b : Boundary) → isContr (fiber restrict b)
    unique b = isEquiv.equiv-proof (snd universal) b

  -- A competing base with the universal mapping property is equivalent
  -- to C by the canonical comparison. Only targets C and B are needed.
  module Candidate (B : Type₀) (p : V → B) (q : (e : E) → p (s e) ≡ p (t e)) where
    canonical : C → B
    canonical = Universal.fill (λ _ → B) (p , q)

    read : (X : Type₀) → (B → X) → Universal.Boundary (λ _ → X)
    read X h = (λ v → h (p v)) , (λ e → cong h (q e))

    forced : ((X : Type₀) → isEquiv (read X)) → C ≃ B
    forced h = isoToEquiv (iso canonical u right left)
      where
      F : (X : Type₀) → (B → X) ≃ Universal.Boundary (λ _ → X)
      F X = read X , h X

      u : B → C
      u = invEq (F C) (keep , link)

      left : (x : C) → u (canonical x) ≡ x
      left = funExt⁻ (sym (Universal.recover (λ _ → C) (λ x → u (canonical x)))
                     ∙ cong (Universal.fill (λ _ → C)) (secEq (F C) (keep , link))
                     ∙ Universal.recover (λ _ → C) (λ x → x))

      right : (x : B) → canonical (u x) ≡ x
      right = funExt⁻
        (sym (retEq (F B) (λ x → canonical (u x)))
        ∙ cong (invEq (F B)) (cong (Universal.restrict (λ _ → B))
                                    (funExt (λ x → cong canonical (left x))))
        ∙ retEq (F B) (λ x → x))

  -- A type-valued client is exactly a choice of old fibers with
  -- equivalences along the specified comparisons. This equivalence of
  -- large types is a metatheorem, never an object-level generator.
  families : (C → Type₀) ≃
             (Σ[ P ∈ (V → Type₀) ] ((e : E) → P (s e) ≃ P (t e)))
  families = compEquiv (Universal.universal (λ _ → Type₀))
                       (Σ-cong-equiv-snd (λ P → equivΠCod (λ e → univalence)))

  module Labeled (P : V → Type₀) (a : (e : E) → P (s e) ≃ P (t e)) where
    family : C → Type₀
    family (keep v) = P v
    family (link e i) = ua (a e) i

    execute : (e : E) (x : P (s e)) → subst family (link e) x ≡ fst (a e) x
    execute e x = uaβ (a e) x

    Compatible : ((v : V) → P v) → Type₀
    Compatible k = (e : E) → fst (a e) (k (s e)) ≡ k (t e)

    extend : (k : (v : V) → P v) → Compatible k → (x : C) → family x
    extend k h = Universal.fill family
      (k , (λ e → toPathP (execute e (k (s e)) ∙ h e)))

    necessary : (u : (x : C) → family x) → Compatible (λ v → u (keep v))
    necessary u e = sym (execute e (u (keep (s e)))) ∙ fromPathP (cong u (link e))

    -- Mere realization of this ONE client, without freeness.
    record Realization : Type₁ where
      field
        B : Type₀
        point : V → B
        edge : (e : E) → point (s e) ≡ point (t e)
        D : B → Type₀
        frame : (v : V) → D (point v) ≃ P v
        agrees : (e : E) (x : D (point (s e))) →
                 fst (frame (t e)) (subst D (edge e) x) ≡ fst (a e) (fst (frame (s e)) x)
    open Realization

    free : Realization
    free .B = C
    free .point = keep
    free .edge = link
    free .D = family
    free .frame v = idEquiv (P v)
    free .agrees = execute

    -- From here on the criterion uses old zigzags and equivalences.
    -- No connectivity decision or choice from mere existence is used.
    module Trace (r : V) where
      action : {v : V} → Walk r v → P r ≃ P v
      action start = idEquiv (P r)
      action (forward e w) = compEquiv (action w) (a e)
      action (backward e w) = compEquiv (action w) (invEquiv (a e))

      -- Any two walks differing observably at even one value must give
      -- distinct paths in EVERY realization of the transport obligation.
      module Compare (R : Realization) where
        open Replay (point R) (edge R)

        back : (e : E) (z : D R (point R (t e))) →
               fst (frame R (s e)) (subst (D R) (sym (edge R e)) z)
               ≡ invEq (a e) (fst (frame R (t e)) z)
        back e z =
          sym (retEq (a e) (fst (frame R (s e)) y))
          ∙ cong (invEq (a e)) (sym (agrees R e y)
          ∙ cong (fst (frame R (t e))) (substSubst⁻ (D R) (edge R e) z))
          where y = subst (D R) (sym (edge R e)) z

        replay : {v : V} (w : Walk r v) (z : D R (point R r)) →
                 fst (frame R v) (subst (D R) (path w) z)
                 ≡ fst (action w) (fst (frame R r) z)
        replay start z = cong (fst (frame R r)) (transportRefl z)
        replay (forward e w) z =
          cong (fst (frame R (t e))) (substComposite (D R) (path w) (edge R e) z)
          ∙ agrees R e (subst (D R) (path w) z) ∙ cong (fst (a e)) (replay w z)
        replay (backward e w) z =
          cong (fst (frame R (s e))) (substComposite (D R) (path w) (sym (edge R e)) z)
          ∙ back e (subst (D R) (path w) z) ∙ cong (invEq (a e)) (replay w z)

        equal-effect : {v : V} (w w' : Walk r v) → path w ≡ path w' →
                       (x : P r) → fst (action w) x ≡ fst (action w') x
        equal-effect {v} w w' eq x =
          sym (cong (fst (action w)) (secEq (frame R r) x)) ∙ sym (replay w y)
          ∙ cong (λ q → fst (frame R v) (subst (D R) q y)) eq
          ∙ replay w' y ∙ cong (fst (action w')) (secEq (frame R r) x)
          where y = invEq (frame R r) x

        distinguish : {v : V} (w w' : Walk r v) (x : P r) →
                      (fst (action w) x ≡ fst (action w') x → ⊥) → path w ≡ path w' → ⊥
        distinguish w w' x apart eq = apart (equal-effect w w' eq x)

    module Rooted (r : V) (route : (v : V) → Walk r v) where
      open Trace r public

      carry : (v : V) → P r → P v
      carry v = fst (action (route v))

      Flat : Type₀
      Flat = (e : E) (x : P r) → fst (a e) (carry (s e) x) ≡ carry (t e) x

      Failure : Type₀
      Failure = Σ[ e ∈ E ] Σ[ x ∈ P r ] (fst (a e) (carry (s e) x) ≡ carry (t e) x → ⊥)

      -- The success branch supplies a set solution. The other branch
      -- feeds Compare.distinguish at forward e (route (s e)), route (t e).
      test : Search.Exhaustion E → Search.Exhaustion (P r) →
             ((e : E) (x y : P (t e)) → Dec (x ≡ y)) → Flat ⊎ Failure
      test es xs dec = Search.run es (λ e → (x : P r) → ok e x)
                              (λ e → Σ[ x ∈ P r ] (ok e x → ⊥)) per-edge
        where
        ok : E → P r → Type₀
        ok e x = fst (a e) (carry (s e) x) ≡ carry (t e) x

        check : (e : E) (x : P r) → ok e x ⊎ (ok e x → ⊥)
        check e x with dec e (fst (a e) (carry (s e) x)) (carry (t e) x)
        ... | yes h = inl h
        ... | no h = inr h

        per-edge : (e : E) → ((x : P r) → ok e x) ⊎ (Σ[ x ∈ P r ] (ok e x → ⊥))
        per-edge e = Search.run xs (ok e) (λ x → ok e x → ⊥) (check e)

      forced-paths : Failure → (R : Realization) →
        Σ[ v ∈ V ] Σ[ p ∈ (point R r ≡ point R v) ] Σ[ q ∈ (point R r ≡ point R v) ]
          (p ≡ q → ⊥)
      forced-paths (e , x , apart) R =
        t e , path w , path w' , Compare.distinguish R w w' x apart
        where
        open Replay (point R) (edge R)
        w = forward e (route (s e))
        w' = route (t e)

      -- A compatible assignment is determined at all vertices by its
      -- root value. Higher coherence of the witnesses is not asserted.
      propagate : (k : (v : V) → P v) (h : Compatible k) {v : V} (w : Walk r v) →
                  fst (action w) (k r) ≡ k v
      propagate k h start = refl
      propagate k h (forward e w) = cong (fst (a e)) (propagate k h w) ∙ h e
      propagate k h (backward e w) =
        cong (invEq (a e)) (propagate k h w ∙ sym (h e)) ∙ retEq (a e) (k (s e))

      -- Flatness also characterizes the ability to continue every root
      -- value coherently, with no appeal to paths of the completion.
      AllValues : Type₀
      AllValues = (x : P r) → Σ[ k ∈ ((v : V) → P v) ] Σ[ h ∈ Compatible k ] (k r ≡ x)

      flat-continues : Flat → AllValues
      flat-continues h x = k , ok , at-root
        where
        y = invEq (action (route r)) x
        k = λ v → carry v y
        ok = λ e → h e y
        at-root = secEq (action (route r)) x

      continues-flat : AllValues → Flat
      continues-flat all e x =
        cong (fst (a e)) (coincides (s e)) ∙ h e ∙ sym (coincides (t e))
        where
        k = fst (all x)
        h = fst (snd (all x))
        coincides : (v : V) → carry v x ≡ k v
        coincides v = cong (carry v) (sym (snd (snd (all x)))) ∙ propagate k h (route v)

      module Check (R : Realization) (hB : isSet (B R)) where
        set-implies-flat : Flat
        set-implies-flat e =
          Compare.equal-effect R (forward e (route (s e))) (route (t e)) (hB _ _ _ _)

      flat-solution : Flat → Realization
      flat-solution h .B = Unit
      flat-solution h .point _ = tt
      flat-solution h .edge _ = refl
      flat-solution h .D _ = P r
      flat-solution h .frame v = action (route v)
      flat-solution h .agrees e x = cong (carry (t e)) (transportRefl x) ∙ sym (h e x)

      solution-is-set : (h : Flat) → isSet (B (flat-solution h))
      solution-is-set h = isSetUnit

    -- Flatness as a condition of inhabitation does not depend on root
    -- or chosen routes. This need not identify the higher witnesses.
    reroute : (r r' : V) (d : (v : V) → Walk r v) (d' : (v : V) → Walk r' v)
            → Rooted.Flat r d → Rooted.Flat r' d'
    reroute r r' d d' h =
      Rooted.Check.set-implies-flat r' d' (Rooted.flat-solution r d h)
                                         (Rooted.solution-is-set r d h)

-- A change of representation can implement an edge by a whole finite
-- walk. One such simulation pulls back solutions without changing
-- their base or family. Simulations both ways imply equivalence of
-- solvability, without assuming the two free spaces equivalent.
module Simulation {V E W J : Type₀}
                  {s t : E → V} {u v : J → W}
                  {P : V → Type₀} {Q : W → Type₀}
                  (a : (e : E) → P (s e) ≃ P (t e))
                  (b : (j : J) → Q (u j) ≃ Q (v j))
                  (i : V → W)
                  (w : (e : E) → Graph.Walk u v (i (s e)) (i (t e)))
                  (c : (x : V) → Q (i x) ≃ P x)
                  (square : (e : E) (y : Q (i (s e))) →
                    fst (c (t e)) (fst (Graph.Labeled.Trace.action u v Q b (i (s e)) (w e)) y)
                    ≡ fst (a e) (fst (c (s e)) y)) where
  module A = Graph.Labeled s t P a
  module H = Graph.Labeled u v Q b
  open A.Realization
  module R = H.Realization

  pull : H.Realization → A.Realization
  pull h .B = R.B h
  pull h .point x = R.point h (i x)
  pull h .edge e = Graph.Replay.path u v (R.point h) (R.edge h) (w e)
  pull h .D = R.D h
  pull h .frame x = compEquiv (R.frame h (i x)) (c x)
  pull h .agrees e z =
    cong (fst (c (t e))) (H.Trace.Compare.replay (i (s e)) h (w e) z)
    ∙ square e (fst (R.frame h (i (s e))) z)

  pull-flat : (r : V) (d : (x : V) → Graph.Walk s t r x)
              (r' : W) (d' : (y : W) → Graph.Walk u v r' y) →
              H.Rooted.Flat r' d' → A.Rooted.Flat r d
  pull-flat r d r' d' h =
    A.Rooted.Check.set-implies-flat r d (pull (H.Rooted.flat-solution r' d' h)) isSetUnit

-- Two formerly distinct vertices. A comparison concerns their images
-- in a new context. One cannot at the same time recover all old tests
-- distinguishing the vertices through that context.
module Parallel where
  open Graph {Bool} {Bool} (λ _ → false) (λ _ → true)

  old-separation : false ≡ true → ⊥
  old-separation = false≢true

  new-link : keep false ≡ keep true
  new-link = link false

  -- The two independent comparisons form the suspension of Bool.
  -- This identifies the *free* answer, before imposing any equations.
  circle : S¹ ≃ C
  circle = compEquiv S¹≃SuspBool (isoToEquiv (iso into out right left))
    where
    into : Susp Bool → C
    into north = keep false
    into south = keep true
    into (merid b i) = link b i

    out : C → Susp Bool
    out (keep false) = north
    out (keep true) = south
    out (link b i) = merid b i

    right : (x : C) → into (out x) ≡ x
    right (keep false) = refl
    right (keep true) = refl
    right (link b i) = refl

    left : (x : Susp Bool) → out (into x) ≡ x
    left north = refl
    left south = refl
    left (merid b i) = refl

  no-retraction : (f : C → Bool) → ((v : Bool) → f (keep v) ≡ v) → ⊥
  no-retraction f h = old-separation (sym (h false) ∙ cong f new-link ∙ h true)

  route : (v : Bool) → Walk false v
  route false = start
  route true = forward false start

  a : Bool → Bool ≃ Bool
  a false = idEquiv Bool
  a true = notEquiv

  module Swap = Labeled (λ _ → Bool) a
  module S = Swap.Rooted false route
  module Plain = Labeled (λ _ → Bool) (λ _ → idEquiv Bool)
  module T = Plain.Rooted false route

  -- A single plain client admits a collapsed realization.
  flat : T.Flat
  flat _ _ = refl

  collapsed : Plain.Realization
  collapsed = T.flat-solution flat

  -- The second client witnesses an obstruction entirely on old data.
  conflict : S.Flat → ⊥
  conflict h = true≢false (h true false)

  bits : Search.Exhaustion Bool
  bits = (false ∷ true ∷ []) , λ { false → inl refl ; true → inr (inl refl) }

  passes : {X Y : Type₀} → X ⊎ Y → Bool
  passes (inl _) = true
  passes (inr _) = false

  plain-test : passes (T.test bits bits (λ _ → _≟_)) ≡ true
  plain-test = refl

  swap-test : passes (S.test bits bits (λ _ → _≟_)) ≡ false
  swap-test = refl

  open Swap.Realization

  no-set-base : (R : Swap.Realization) → isSet (B R) → ⊥
  no-set-base R h = conflict (S.Check.set-implies-flat R h)

  -- The two generating paths themselves must differ, even when the
  -- relation on the two old vertices was all that mattered initially.
  distinct : (R : Swap.Realization) → edge R false ≡ edge R true → ⊥
  distinct R eq = S.Compare.distinguish R (forward false start) (forward true start)
                    true true≢false (cong (λ q → refl ∙ q) eq)

  free-distinct : link false ≡ link true → ⊥
  free-distinct = distinct Swap.free

  -- A set-valued base cannot have the full universal mapping property
  -- even if the only client one first proposed was the plain client.
  no-universal-set : (X : Type₀) (p : Bool → X) (q : Bool → p false ≡ p true) →
                     isSet X → ((Y : Type₀) → isEquiv (Candidate.read X p q Y)) → ⊥
  no-universal-set X p q setX h = free-distinct
    (isOfHLevelRespectEquiv 2 (invEquiv (Candidate.forced X p q h)) setX
      _ _ (link false) (link true))

  -- Transport execution is weaker than an invariant selection of a
  -- value. Here neither choice at the first vertex can be continued.
  no-fixed : (x : Bool) → x ≡ fst notEquiv x → ⊥
  no-fixed false = false≢true
  no-fixed true = true≢false

  no-assignment : (k : Bool → Bool) → Swap.Compatible k → ⊥
  no-assignment k h = no-fixed (k false) (h false ∙ sym (h true))

  no-section : ((x : C) → Swap.family x) → ⊥
  no-section u = no-assignment (λ v → u (keep v)) (Swap.necessary u)

  -- The plain graph and a single isolated vertex simulate each other
  -- for this one label system, but have inequivalent free completions.
  -- Thus an observational equivalence for one client cannot by itself
  -- justify counting every syntactic edge as an independent generator.
  module Point = Graph {Unit} {⊥} (λ _ → tt) (λ _ → tt)
  module Alone = Point.Labeled (λ _ → Bool) (λ _ → idEquiv Bool)

  module Down = Simulation {Bool} {Bool} {Unit} {⊥}
                 {λ _ → false} {λ _ → true} {λ _ → tt} {λ _ → tt}
                 {λ _ → Bool} {λ _ → Bool}
                 (λ _ → idEquiv Bool) (λ _ → idEquiv Bool)
                 (λ _ → tt) (λ _ → Point.start) (λ _ → idEquiv Bool) (λ _ _ → refl)

  module Up = Simulation {Unit} {⊥} {Bool} {Bool}
               {λ _ → tt} {λ _ → tt} {λ _ → false} {λ _ → true}
               {λ _ → Bool} {λ _ → Bool}
               (λ _ → idEquiv Bool) (λ _ → idEquiv Bool)
               (λ _ → false) (λ ()) (λ _ → idEquiv Bool) (λ ())

  first : Alone.Realization → Plain.Realization
  first = Down.pull

  second : Plain.Realization → Alone.Realization
  second = Up.pull

  one : isContr Point.C
  one = Point.keep tt , Point.Universal.fill (λ x → Point.keep tt ≡ x) ((λ _ → refl) , λ ())

  different : C ≃ Point.C → ⊥
  different eq = free-distinct (isOfHLevelRespectEquiv 2 (invEquiv eq)
                                (isProp→isSet (isContr→isProp one)) _ _ (link false) (link true))
