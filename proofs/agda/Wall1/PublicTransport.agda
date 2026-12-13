{-# OPTIONS --safe --cubical --guardedness #-}

module Wall1.PublicTransport where

-- Static comparison at ONE inherited history, before any intervention.
-- Each edge acts on the entire displayed fiber by an equivalence.
-- This is a scope condition. Actual overlapping views may only
-- share part of their data. Private marks need not be transported.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; idEquiv; invEq; retEq; secEq; compEquiv)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.Sum.Base using (inl; inr)
open import Cubical.Relation.Nullary.Base using (Dec)
open import Cubical.Data.Bool using (Bool; true; false; true≢false; not; notnot; _⊕_; ⊕-identityʳ)
open import Cubical.Data.Sigma using (Σ≡Prop)
import Wall1.FreeComparison as Free
import Wall1.SymmetricChoice as Choice
open import Wall1.FixedJet using (Jet)
open import Wall1.Connection using (Problem; request)

module Snapshot {V E : Type₀} (s t : E → V)
                (P : V → Type₀) (a : (e : E) → P (s e) ≃ P (t e))
                (r : V) where
  module G = Free.Graph s t
  open G using (Walk; start; forward; backward)
  module L = G.Labeled P a
  open L.Trace r using (action)

  send : {v : V} → Walk r v → P r → P v
  send w = fst (action w)

  -- Return along the second walk. No connection, composition of paths
  -- or higher inductive type is needed for the operational tests.
  close : {v : V} → Walk r v → Walk r v → Walk r r
  close u start = u
  close u (forward e w) = close (backward e u) w
  close u (backward e w) = close (forward e u) w

  cancel : {v : V} (u w : Walk r v) (x : P r) →
           send w (send (close u w) x) ≡ send u x
  cancel u start x = refl
  cancel u (forward e w) x =
    cong (fst (a e)) (cancel (backward e u) w x) ∙ secEq (a e) (send u x)
  cancel u (backward e w) x =
    cong (invEq (a e)) (cancel (forward e u) w x) ∙ retEq (a e) (send u x)

  Fixed : P r → Type₀
  Fixed x = (w : Walk r r) → send w x ≡ x

  steady : {v : V} (u w : Walk r v) (x : P r) → Fixed x → send u x ≡ send w x
  steady u w x fixed = sym (cancel u w x) ∙ cong (send w) (fixed (close u w))

  Moving : Type₀
  Moving = Σ[ x ∈ P r ] Σ[ w ∈ Walk r r ] (send w x ≡ x → ⊥)

  -- Observe two PASSIVE comparisons of one value with a single
  -- local test at their common endpoint. Varying the starting value
  -- or changing the endpoint's test between trials invalidates it.
  module Tests (Q : V → Type₀) (answer : (v : V) → Q v → P v → Bool) where
    Difference : Type₀
    Difference = Σ[ v ∈ V ] Σ[ x ∈ P r ] Σ[ u ∈ Walk r v ] Σ[ w ∈ Walk r v ]
                 Σ[ q ∈ Q v ] (answer v q (send u x) ≡ answer v q (send w x) → ⊥)

    detects : Difference → Moving
    detects (v , x , u , w , q , ne) =
      x , close u w , λ h → ne (cong (answer v q) (sym (cancel u w x) ∙ cong (send w) h))

    -- Constructive apartness separation at the reference chart suffices.
    Separates : Type₀
    Separates = (x y : P r) → (x ≡ y → ⊥) →
                Σ[ q ∈ Q r ] (answer r q x ≡ answer r q y → ⊥)

    exposes : Separates → Moving → Difference
    exposes sep (x , w , ne) = r , x , w , start , sep (send w x) x ne

  -- If every probe is itself invariant with the same name at the
  -- two ends, it cannot detect holonomy. In particular, a family of
  -- such probes reflecting equality forces every return to act trivially.
  module Uniform (Q : Type₀) (answer : (v : V) → Q → P v → Bool)
        (uniform : (e : E) (q : Q) (x : P (s e)) →
          answer (t e) q (fst (a e) x) ≡ answer (s e) q x) where
    module T = Tests (λ _ → Q) answer

    invariant : {v : V} (w : Walk r v) (q : Q) (x : P r) →
                answer v q (send w x) ≡ answer r q x
    invariant start q x = refl
    invariant (forward e w) q x = uniform e q (send w x) ∙ invariant w q x
    invariant (backward e w) q x =
      sym (uniform e q (invEq (a e) (send w x)))
      ∙ cong (answer (t e) q) (secEq (a e) (send w x)) ∙ invariant w q x

    blind : T.Difference → ⊥
    blind (v , x , u , w , q , ne) = ne (invariant u q x ∙ sym (invariant w q x))

    forced : ((x y : P r) → ((q : Q) → answer r q x ≡ answer r q y) → x ≡ y) →
             (x : P r) → Fixed x
    forced reflects x w = reflects (send w x) x (λ q → invariant w q x)

  -- Every realization in the sense of FreeComparison, including one
  -- imposing further relations on walks, inherits a moving loop.
  -- We do not infer the existence of a connection on the given jet.
  module Realize (R : L.Realization) (m : Moving) where
    open L.Realization R
    module C = L.Trace.Compare r R
    open G.Replay point edge

    x = fst m
    w = fst (snd m)
    z = invEq (frame r) x

    problem : Jet → Problem
    problem T = request T B D (point r) (path w) z

    motion : (T : Jet) → Problem.Motion (problem T)
    motion T h = snd (snd m) (sym (cong (send w) (secEq (frame r) x))
      ∙ sym (C.replay w z) ∙ cong (fst (frame r)) h ∙ secEq (frame r) x)

    pay : (T : Jet) → Problem.Ext (problem T) → Problem.Payment (problem T)
    pay T = Problem.complete (problem T) (motion T)

  module Connected (route : (v : V) → Walk r v) where
    module R = L.Rooted r route
    open R using (Flat; carry; Failure; propagate)
    module Public = Choice.Graph.Labels s t P a

    Sections = Public.External
    Invariant = Σ (P r) Fixed

    read : Sections → Invariant
    read (k , h) = k r , propagate k h

    share : Invariant → Sections
    share (x , fixed) = (λ v → carry v x) ,
      λ e → steady (forward e (route (s e))) (route (t e)) x fixed

    -- The correspondences are inverse on all data, including evidence,
    -- for set-valued fibers. The route at the root need not be trivial.
    module Sets (sets : (v : V) → isSet (P v)) where
      recover : (u : Invariant) → read (share u) ≡ u
      recover (x , fixed) = Σ≡Prop (λ y → isPropΠ λ w → sets r _ _) (fixed (route r))

      restore : (k : Sections) → share (read k) ≡ k
      restore (k , h) = Σ≡Prop (λ l → isPropΠ λ e → sets (t e) _ _)
                               (funExt (λ v → propagate k h (route v)))

      fixed-sections : Sections ≃ Invariant
      fixed-sections = isoToEquiv (iso read share recover restore)

      fixed-internal : ((x : G.C) → L.family x) ≃ Invariant
      fixed-internal = compEquiv Public.descent fixed-sections

    -- If every candidate value has to be readable as a coherent
    -- shared mark, the whole action is forced to have trivial holonomy.
    flat-fixes : Flat → (x : P r) → Fixed x
    flat-fixes f x = subst Fixed (snd (snd d)) (propagate (fst d) (fst (snd d)))
      where d = R.flat-continues f x

    fixed-flat : ((x : P r) → Fixed x) → Flat
    fixed-flat all e x = steady (forward e (route (s e))) (route (t e)) x (all x)

    -- R.test (a finite scan in FreeComparison) returns Flat or Failure
    -- given exhaustions and local equality decisions. Failure therefore
    -- yields an explicit moving return, not just a negated universal.
    failed-moves : Failure → Moving
    failed-moves (e , x , ne) = x , close u w , λ h → ne
      (sym (cancel u w x) ∙ cong (send w) h)
      where
      u = forward e (route (s e))
      w = route (t e)

    -- A root fiber replaces the whole specified interface exactly
    -- when the action is flat AND all the payload is covariant.
    -- Q and M are common names. Tests involving extra vertex labels
    -- or private facts must be included here to be covered by the claim.
    module Marked (M Q : Type₀) (mark : (v : V) → M → P v)
                  (allow : (v : V) → Q → P v → Bool) where
      record Coherent : Type₀ where
        field
          trivial : Flat
          shared : (m : M) → L.Compatible (λ v → mark v m)
          uniform : (e : E) (q : Q) (x : P (s e)) →
                    allow (t e) q (fst (a e) x) ≡ allow (s e) q x

      record OneChart : Type₀ where
        field
          frame : (v : V) → P r ≃ P v
          compares : (e : E) (x : P r) →
                     fst (a e) (fst (frame (s e)) x) ≡ fst (frame (t e)) x
          remembers : (v : V) (m : M) → fst (frame v) (mark r m) ≡ mark v m
          predicts : (v : V) (q : Q) (x : P r) →
                     allow v q (fst (frame v) x) ≡ allow r q x

      -- Neither the isomorphisms nor any chosen presentation
      -- have to be unique. These are implications of inhabitation.
      module Reduce (h : Coherent) where
        open Coherent h
        open Uniform Q allow uniform using (invariant)

        compress : OneChart
        compress = record { frame = λ v → action (route v)
                          ; compares = trivial
                          ; remembers = λ v m → propagate (λ i → mark i m)
                                                    (shared m) (route v)
                          ; predicts = λ v → invariant (route v) }

      module Require (c : OneChart) where
        open OneChart c

        all : R.AllValues
        all x = (λ v → fst (frame v) y) , (λ e → compares e y) , secEq (frame r) x
          where y = invEq (frame r) x

        edge : (e : E) (q : Q) (x : P (s e)) →
               allow (t e) q (fst (a e) x) ≡ allow (s e) q x
        edge e q x =
          cong (λ z → allow (t e) q (fst (a e) z)) (sym eq)
          ∙ cong (allow (t e) q) (compares e y)
          ∙ predicts (t e) q y ∙ sym (predicts (s e) q y)
          ∙ cong (allow (s e) q) eq
          where
          y = invEq (frame (s e)) x
          eq = secEq (frame (s e)) x

        necessary : Coherent
        necessary = record
          { trivial = R.continues-flat all
          ; shared = λ m e → cong (fst (a e)) (sym (remembers (s e) m))
                             ∙ compares e (mark r m) ∙ remembers (t e) m
          ; uniform = edge }

        agreement : (v : V) (m : M) (q : Q) →
                    allow v q (mark v m) ≡ allow r q (mark r m)
        agreement v m q =
          cong (allow v q) (sym (remembers v m)) ∙ predicts v q (mark r m)

-- A commitment is a different operation. It can change admissibility
-- even when both the earlier and the later passive transport are flat.
-- This example has two vertices and two parallel arrows, so it includes
-- a cycle. Transport on bits is the identity on every generator.
module Controls where
  open Free.Parallel using (flat; route)
  module A = Snapshot {Bool} {Bool} (λ _ → false) (λ _ → true)
                      (λ _ → Bool) (λ _ → idEquiv Bool) false
  module F = A.Connected route

  owner : (v : Bool) → Bool → Bool
  owner v m = v

  test : Bool → Bool → Bool → Bool
  test v q x = x

  module Separate = F.Marked Bool Bool owner test

  flat-but-distinct : Separate.OneChart → ⊥
  flat-but-distinct c = true≢false (Separate.Require.agreement c true false true)

  -- Distinct answers across histories are consistent even with
  -- agreement inside every snapshot. Here a shared mark changes.
  module At (h : Bool) where
    module K = F.Marked Bool Bool (λ _ _ → h) test

    reducible : K.OneChart
    reducible = K.Reduce.compress
      (record { trivial = flat ; shared = λ _ _ → refl ; uniform = λ _ _ _ → refl })

    no-motion : A.Moving → ⊥
    no-motion (x , w , ne) = ne (F.flat-fixes flat x w)

    decision : Bool → Bool
    decision v = test v false h

  changed : At.decision true true ≡ At.decision false true → ⊥
  changed = true≢false

-- A directed step may enlarge the fibers. If its squares commute on
-- inherited values, no previously fixed value acquires motion along
-- an old loop. If the step reflects equality, existing motion persists.
-- The graph here is held fixed. New edges are outside this claim.
module Step {V E : Type₀} (s t : E → V)
            {P D : V → Type₀}
            (a : (e : E) → P (s e) ≃ P (t e))
            (b : (e : E) → D (s e) ≃ D (t e))
            (push : (v : V) → P v → D v)
            (square : (e : E) (x : P (s e)) →
              fst (b e) (push (s e) x) ≡ push (t e) (fst (a e) x))
            (r : V) where
  module Old = Snapshot s t P a r
  module New = Snapshot s t D b r
  open Free.Graph s t using (Walk; start; forward; backward)

  back : (e : E) (x : P (t e)) →
         invEq (b e) (push (t e) x) ≡ push (s e) (invEq (a e) x)
  back e x =
    cong (invEq (b e)) (sym (cong (push (t e)) (secEq (a e) x))
                         ∙ sym (square e (invEq (a e) x)))
    ∙ retEq (b e) (push (s e) (invEq (a e) x))

  commute : {v : V} (w : Walk r v) (x : P r) →
            New.send w (push r x) ≡ push v (Old.send w x)
  commute start x = refl
  commute (forward e w) x =
    cong (fst (b e)) (commute w x) ∙ square e (Old.send w x)
  commute (backward e w) x =
    cong (invEq (b e)) (commute w x) ∙ back e (Old.send w x)

  fixed : (x : P r) → Old.Fixed x → New.Fixed (push r x)
  fixed x h w = commute w x ∙ cong (push r) (h w)

  fresh : ((x : P r) → Old.Fixed x) → (m : New.Moving) →
          (x : P r) → push r x ≡ fst m → ⊥
  fresh all (y , w , ne) x eq = ne (subst New.Fixed eq (fixed x (all x)) w)

  persists : ((x y : P r) → push r x ≡ push r y → x ≡ y) →
             Old.Moving → New.Moving
  persists inj (x , w , ne) = push r x , w , λ eq →
    ne (inj _ _ (sym (commute w x) ∙ eq))

  covers : ((y : D r) → Σ[ x ∈ P r ] (push r x ≡ y)) →
           ((x : P r) → Old.Fixed x) → (y : D r) → New.Fixed y
  covers split all y =
    subst New.Fixed (snd (split y)) (fixed (fst (split y)) (all (fst (split y))))

-- A named probe can have its own transport. In that case invariance
-- of the pairing is consistent with observable route dependence.
-- Carrying BOTH the probe and the value preserves the answer. Leaving
-- the probe at the root and sending only the value may change it.
module Pairing {V E : Type₀} (s t : E → V)
               (P Q : V → Type₀)
               (a : (e : E) → P (s e) ≃ P (t e))
               (b : (e : E) → Q (s e) ≃ Q (t e))
               (answer : (v : V) → Q v → P v → Bool)
               (invariant : (e : E) (q : Q (s e)) (x : P (s e)) →
                 answer (t e) (fst (b e) q) (fst (a e) x) ≡ answer (s e) q x)
               (r : V) where
  module Data = Snapshot s t P a r
  module Probe = Snapshot s t Q b r
  module Read = Data.Tests Q answer
  module Dual = Probe.Tests P (λ v x q → answer v q x)
  open Free.Graph s t using (Walk; start; forward; backward)

  simultaneous : {v : V} (w : Walk r v) (q : Q r) (x : P r) →
                 answer v (Probe.send w q) (Data.send w x) ≡ answer r q x
  simultaneous start q x = refl
  simultaneous (forward e w) q x =
    invariant e (Probe.send w q) (Data.send w x) ∙ simultaneous w q x
  simultaneous (backward e w) q x =
    sym (invariant e (invEq (b e) (Probe.send w q)) (invEq (a e) (Data.send w x)))
    ∙ cong₂ (answer (t e)) (secEq (b e) (Probe.send w q)) (secEq (a e) (Data.send w x))
    ∙ simultaneous w q x

  -- Both implications retain the very same loop.
  probe-moves : Read.Separates → Data.Moving → Probe.Moving
  probe-moves sep (x , w , moved) = q , w , λ eq →
    snd test (cong (λ z → answer r z (Data.send w x)) (sym eq) ∙ simultaneous w q x)
    where
    test = sep (Data.send w x) x moved
    q = fst test

  data-moves : Dual.Separates → Probe.Moving → Data.Moving
  data-moves sep (q , w , moved) = x , w , λ eq →
    snd test (cong (answer r (Probe.send w q)) (sym eq) ∙ simultaneous w q x)
    where
    test = sep (Probe.send w q) q moved
    x = fst test

-- Both the fixed and moving parts can be inhabited on the same
-- paths. Thus one uniformly readable committed record does not force
-- an entire fiber to be fixed.
module Extension where
  open Free.Parallel using (route; flat)
  data Payload : Type₀ where
    saved : Bool → Payload
    extra : Bool → Payload

  swap : Payload → Payload
  swap (saved x) = saved x
  swap (extra x) = extra (not x)

  twice : (x : Payload) → swap (swap x) ≡ x
  twice (saved x) = refl
  twice (extra x) = cong extra (notnot x)

  label : Bool → Payload ≃ Payload
  label false = idEquiv Payload
  label true = isoToEquiv (iso swap swap twice twice)

  square : (e x : Bool) → fst (label e) (saved x) ≡ saved x
  square false x = refl
  square true x = refl

  module S = Step {Bool} {Bool} (λ _ → false) (λ _ → true)
            {λ _ → Bool} {λ _ → Payload} (λ _ → idEquiv Bool) label
            (λ _ → saved) square false
  module G = S.New.G

  visible : (x : Bool) → S.New.Fixed (saved x)
  visible x = S.fixed x (Controls.F.flat-fixes flat x)

  probe : Payload → Bool
  probe (saved x) = x
  probe (extra x) = x

  module T = S.New.Tests (λ _ → Bool) (λ _ _ → probe)

  two-routes : T.Difference
  two-routes = true , extra false , G.forward true G.start ,
               G.forward false G.start , false , true≢false

  moving : S.New.Moving
  moving = T.detects two-routes

  only-new : (m : S.New.Moving) (x : Bool) → saved x ≡ fst m → ⊥
  only-new = S.fresh (Controls.F.flat-fixes flat)

-- A binary observation readable in either direction. The two link
-- labels act as identity and swap respectively, on both arguments.
module Binary where
  open Free.Parallel using (a)

  equivariant : (e q x : Bool) → fst (a e) q ⊕ fst (a e) x ≡ q ⊕ x
  equivariant false q x = refl
  equivariant true false x = notnot x
  equivariant true true x = refl

  module B = Pairing {Bool} {Bool} (λ _ → false) (λ _ → true)
    (λ _ → Bool) (λ _ → Bool) a a (λ _ → _⊕_) equivariant false
  module G = B.Data.G

  difference : B.Read.Difference
  difference = true , false , G.forward true G.start ,
               G.forward false G.start , false , true≢false

  observable : B.Read.Separates
  observable x y ne = false , ne

  dual : B.Dual.Separates
  dual x y ne = false , λ h → ne (sym (⊕-identityʳ x) ∙ h ∙ ⊕-identityʳ y)

  moving-probe : B.Probe.Moving
  moving-probe = B.probe-moves observable (B.Read.detects difference)

  moving-value : B.Data.Moving
  moving-value = B.data-moves dual moving-probe

-- A precise collapse criterion for an entire transition system at
-- fixed chart types. An update may be irreversible. Its square is
-- required only on accepted submissions. All charts use the same
-- external names Q for acts. Private or moving inputs need not satisfy
-- this condition.
module Dynamics {V E : Type₀} (s t : E → V)
    (P : V → Type₀) (a : (e : E) → P (s e) ≃ P (t e))
    (r : V) (route : (v : V) → Free.Graph.Walk s t r v)
    {M Q : Type₀} (init : (v : V) → M → P v)
    (allow : (v : V) → Q → P v → Bool)
    (update : (v : V) → Q → P v → P v)
    (coherent : (e : E) (m : M) → fst (a e) (init (s e) m) ≡ init (t e) m)
    (invariant : (e : E) (q : Q) (x : P (s e)) →
       allow (t e) q (fst (a e) x) ≡ allow (s e) q x)
    (square : (e : E) (q : Q) (x : P (s e)) → allow (s e) q x ≡ true →
       fst (a e) (update (s e) q x) ≡ update (t e) q (fst (a e) x)) where

  module D = Snapshot s t P a r
  module C = D.Connected route
  module K = C.Marked M Q init allow
  module U = D.Uniform Q allow invariant
  open D.G using (Walk; start; forward; backward)

  back : (e : E) (q : Q) (x : P (t e)) → allow (t e) q x ≡ true →
    invEq (a e) (update (t e) q x) ≡ update (s e) q (invEq (a e) x)
  back e q x p =
    cong (invEq (a e)) (cong (update (t e) q) (sym (secEq (a e) x))
      ∙ sym (square e q y accepted))
    ∙ retEq (a e) (update (s e) q y)
    where
    y = invEq (a e) x
    accepted = sym (invariant e q y) ∙ cong (allow (t e) q) (secEq (a e) x) ∙ p

  commute : {v : V} (w : Walk r v) (q : Q) (x : P r) → allow r q x ≡ true →
    D.send w (update r q x) ≡ update v q (D.send w x)
  commute start q x p = refl
  commute (forward e w) q x p =
    cong (fst (a e)) (commute w q x p)
    ∙ square e q (D.send w x) (U.invariant w q x ∙ p)
  commute (backward e w) q x p =
    cong (invEq (a e)) (commute w q x p)
    ∙ back e q (D.send w x) (U.invariant w q x ∙ p)

  record Collapse : Type₀ where
    field
      chart : K.OneChart
      integrates : (v : V) (q : Q) (x : P r) → allow r q x ≡ true →
        fst (K.OneChart.frame chart v) (update r q x)
          ≡ update v q (fst (K.OneChart.frame chart v) x)

  sufficient : C.R.Flat → Collapse
  sufficient flat = record
    { chart = K.Reduce.compress (record
        { trivial = flat ; shared = λ m e → coherent e m ; uniform = invariant })
    ; integrates = λ v → commute (route v) }

  necessary : Collapse → C.R.Flat
  necessary c = K.Coherent.trivial (K.Require.necessary (Collapse.chart c))

  -- A positive implication for an independently specified failure
  -- of single-chart simulation. The finite test supplies the witness.
  irreducible : Free.Search.Exhaustion E → Free.Search.Exhaustion (P r) →
    ((e : E) (x y : P (t e)) → Dec (x ≡ y)) →
    (Collapse → ⊥) → D.Moving
  irreducible edges values eq no with C.R.test edges values eq
  ... | inl flat = Cubical.Data.Empty.rec (no (sufficient flat))
  ... | inr bad = C.failed-moves bad

  -- Generated closure: every legal history from a shared seed is
  -- loop-fixed. The proof does not require the connection to be flat.
  data Generated : P r → Type₀ where
    begin : (m : M) → Generated (init r m)
    commit : {x : P r} → Generated x → (q : Q) → allow r q x ≡ true →
             Generated (update r q x)

  fixed : {x : P r} → Generated x → D.Fixed x
  fixed (begin m) = C.R.propagate (λ v → init v m) (λ e → coherent e m)
  fixed (commit {x} h q p) w = commute w q x p ∙ cong (update r q) (fixed h w)

  excluded : (m : D.Moving) → Generated (fst m) → ⊥
  excluded (x , w , ne) h = ne (fixed h w)

  exhaustive : ((x : P r) → Generated x) → Collapse
  exhaustive all = sufficient (C.fixed-flat (λ x → fixed (all x)))
