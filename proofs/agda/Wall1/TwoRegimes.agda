{-# OPTIONS --safe --without-K #-}

module Wall1.TwoRegimes where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.SelfContainmentGenerativity
  using (⊥; ⊥-elim; ⊤; tt; ¬_; _×_; _,_; _⊎_; inl; inr; sym; subst
        ; _≤_; ≤-refl; s≤s; ActivationKind; c-iface
        ; Disposition; disp-derivable; disp-underivable; disp-unknown
        ; GuardedStep; AcceptS0; accept-S0; TotalDischarge; DemandConnected
        ; AcceptSPlus; module ReachableTwoStepCountermodel)
open import Wall1.Marginal
  using (Gain; Productive; _⊑_; Dominates; Prime; rollback; never-self
        ; dominates-trans; minimal; prime?; exists?; Dec; Member; here; there; Recoding)

-- Paper 0 §5.6 with Paper 1 TP §1 as its debt branch. Fix the
-- predecessor ONCE across all proposals. Question is the type of
-- positively activated clients, including levels, provenance and
-- shared computation data. Deriving this type from history is external.
record Agenda : Set₁ where
  field
    Question : Set
    kind : Question → ActivationKind
    Old Missing : Question → Set
    exclusive : (q : Question) → Old q → Missing q → ⊥

  Live Clear : Set
  Live = Σ Question Missing
  Clear = (q : Question) → Old q

  disjoint : Live → ¬ Clear
  disjoint (q , u) clear = exclusive q (clear q) u

record Proposal (H : Agenda) : Set₁ where
  open Agenda H
  field
    Clause : Set
    Paid : Clause → Set
    Admissible : Set
    Fills : Question → Set
    Uses : {q : Question} → Fills q → Clause → Set
    unpaid : {q : Question} (p : Fills q) →
             ((k : Clause) → Uses p k → ¬ Paid k) → Old q

  guard : GuardedStep
  guard = record
    { Clause = Clause ; IsPaid = Paid ; Obligation = Question
    ; obl-kind = kind ; DerivableInB = Old ; UnderivInB = Missing
    ; disp-disjoint = exclusive ; CL-admissible = Admissible
    ; DischargeProof = Fills ; UsesClause = Uses
    ; unpaid-discharge-in-B = unpaid }

-- No additional assumptions are needed to decompose a single old GuardedStep.
module Split (G : GuardedStep) where
  open GuardedStep G
  history : Agenda
  history = record
    { Question = Obligation ; kind = obl-kind ; Old = DerivableInB
    ; Missing = UnderivInB ; exclusive = disp-disjoint }

  proposal : Proposal history
  proposal = record
    { Clause = Clause ; Paid = IsPaid ; Admissible = CL-admissible
    ; Fills = DischargeProof ; Uses = UsesClause ; unpaid = unpaid-discharge-in-B }

  exact : Proposal.guard proposal ≡ G
  exact = refl

-- Coverage is of the supplied active client type. Even an explicit
-- underivability certificate for one question cannot settle its neighbors.
Known : {A B : Set} → Disposition A B ⊤ → Set
Known (disp-derivable _) = ⊤
Known (disp-underivable _) = ⊤
Known (disp-unknown _) = ⊥

read-known : {A B : Set} (r : Disposition A B ⊤) → Known r → A ⊎ B
read-known (disp-derivable d) _ = inl d
read-known (disp-underivable u) _ = inr u
read-known (disp-unknown _) ()

record Survey (H : Agenda) : Set₁ where
  open Agenda H
  field
    listed : List Question
    report : (q : Question) → Disposition (Old q) (Missing q) ⊤

  Complete Unknown Omitted : Set
  Complete = ((q : Question) → Member q listed) × ((q : Question) → Known (report q))
  Unknown = Σ Question (λ q → report q ≡ disp-unknown tt)
  Omitted = Σ Question (λ q → ¬ Member q listed)

  unknown-blocks : Unknown → ¬ Complete
  unknown-blocks (q , eq) (_ , settled) = subst Known eq (settled q)

  omission-blocks : Omitted → ¬ Complete
  omission-blocks (q , no) (all , _) = no (all q)

  classify : Complete → Live ⊎ Clear
  classify (covers , known) with search listed
    where
      search : (xs : List Question) → Live ⊎ ((q : Question) → Member q xs → Old q)
      search [] = inr (λ _ ())
      search (q ∷ qs) with read-known (report q) (known q)
      ... | inr u = inl (q , u)
      ... | inl d with search qs
      ...   | inl o = inl o
      ...   | inr f = inr λ { .q here → d ; x (there i) → f x i }
  ... | inl o = inl o
  ... | inr f = inr (λ q → f q (covers q))

-- The host supplies the present cone, executable observations and scale.
-- Critical is a threshold on a gain profile and its stabilization burden.
-- Neither a candidate name nor a future stage is an argument. Weakening
-- preserves existing observations. The host must justify the inputs and
-- check that they do not themselves encode a target trajectory.
record Cone (H : Agenda) : Set₁ where
  field
    X : Set
    offer : X → Proposal H
    Part : X → X → Set
    Test : Set
    before : Test → Set
    after : X → Test → Set
    weakening : (x : X) → before ⊑ after x
    burden : X → Nat
    Critical : (Test → Set) → Nat → Set

  G : X → GuardedStep
  G x = Proposal.guard (offer x)

  delta : X → Test → Set
  delta x = Gain before (after x)

  Open : X → Set
  Open x = Productive before (after x) × Critical (delta x) (burden x)

module Select {H : Agenda} (s : Survey H) (c : Cone H) where
  open Agenda H
  open Survey s
  open Cone c

  -- Sufficiency includes constitutive admissibility. A complete survey is
  -- required only once, at the outer certification boundary below.
  data Enough (x : X) : Set where
    settle : Live → Proposal.Admissible (offer x) → TotalDischarge (G x) → Enough x
    extend : Clear → Proposal.Admissible (offer x) → Open x → Enough x

  Connected : {x : X} → Enough x → Set
  Connected {x} (settle _ _ d) = DemandConnected (G x) d
  Connected (extend _ _ _) = ⊤

  Base : X → Set
  Base x = Σ (Enough x) Connected

  -- On a live stage the unranked, connected test recovers the whole S0
  -- contract, including its chosen family of discharge proofs.
  from-S0 : {x : X} → AcceptS0 (G x) → Base x
  from-S0 (accept-S0 q miss cl d dep) = settle (q , miss) cl d , dep

  to-S0 : {x : X} → Live → Base x → AcceptS0 (G x)
  to-S0 _ (settle (q , miss) cl d , dep) = accept-S0 q miss cl d dep
  to-S0 live (extend clear _ _ , _) = ⊥-elim (disjoint live clear)

  preserved : {x : X} (l : Live) (a : AcceptS0 (G x)) → to-S0 {x} l (from-S0 {x} a) ≡ a
  preserved _ a = refl

  when-clear : {x : X} → Clear → Enough x → Open x
  when-clear clear (settle live _ _) = ⊥-elim (disjoint live clear)
  when-clear _ (extend _ _ gain) = gain

  alias-excluded : {x : X} → Clear → after x ⊑ before → ¬ Enough x
  alias-excluded clear replay e = rollback replay (_×_.proj₁ (when-clear clear e))

  -- Paper 0 additionally checks all self-standing proper components. A
  -- clause used by one proof can be avoided by a different proof.
  PrimeBase : X → Set
  PrimeBase x = Base x × Prime Part Enough x

  -- Preserve Paper 1's ties on debt. For open comparisons use strict
  -- Pareto dominance by inclusion of gains and non-increase of burden.
  Better : X → X → Set
  Better y x = Clear × Dominates (delta y) (delta x) (burden y) (burden x)

  record Eligible (x : X) : Set where
    constructor admit
    field
      checked : Complete
      prime-base : PrimeBase x
      unbeaten : (y : X) → PrimeBase y → ¬ Better y x

  advance-debt : {x : X} → Complete → AcceptS0 (G x) → Prime Part Enough x → Eligible x
  advance-debt {x} ok a prime = admit ok (from-S0 {x} a , prime)
    λ y _ (clear , _) → disjoint (AcceptS0.live-obl a , AcceptS0.live-underiv a) clear

  -- No eligible continuation found is weaker than a halt certificate.
  -- A halt covers the entire cone and excludes even sufficient bundles.
  record Halt : Set where
    constructor halt
    field
      checked : Complete
      clear : Clear
      exhausted : (x : X) → ¬ Enough x

  stops-exclude-steps : Halt → (x : X) → ¬ Eligible x
  stops-exclude-steps h x e =
    Halt.exhausted h x (fst (_×_.proj₁ (Eligible.prime-base e)))

  Outcome : Set
  Outcome = (Σ X Eligible) ⊎ Halt

  requires-census : Outcome → Complete
  requires-census (inl (_ , e)) = Eligible.checked e
  requires-census (inr h) = Halt.checked h

  unknown-pends : Unknown → ¬ Outcome
  unknown-pends u result = unknown-blocks u (requires-census result)

  missing-pends : Omitted → ¬ Outcome
  missing-pends u result = omission-blocks u (requires-census result)

  -- An inconsistent inherited demand cannot be paid by positive gain
  -- elsewhere and cannot turn into an empty-ledger halt either.
  infeasible : (q : Question) → Missing q → ((x : X) → ¬ Proposal.Fills (offer x) q) →
               ¬ Outcome
  infeasible q u bad (inr h) = exclusive q (Halt.clear h q) u
  infeasible q u bad (inl (x , e)) with fst (_×_.proj₁ (Eligible.prime-base e))
  ... | settle _ _ d = bad x (d q u)
  ... | extend clear _ _ = exclusive q (clear q) u

  -- A finite covered, decidable, clear stage cannot stop merely because
  -- of primeness or dominance. First descend to a sufficient component,
  -- then along strict Pareto improvements *among* the prime candidates.
  -- The witness returned by descent need not be the only eligible one.
  module FiniteOpen (ok : Complete) (clear : Clear)
                    (xs : List X) (cover : (x : X) → Member x xs)
                    (irreflexive : ∀ x → ¬ Part x x)
                    (transitive : ∀ x y z → Part x y → Part y z → Part x z)
                    (part? : ∀ x y → Dec (Part x y))
                    (enough? : ∀ x → Dec (Enough x))
                    (dominates? : ∀ x y → Dec (Dominates (delta x) (delta y)
                                                       (burden x) (burden y))) where
    private
      tidy : {x : X} (e : Enough x) → Connected e
      tidy (settle l _ _) = ⊥-elim (disjoint l clear)
      tidy (extend _ _ _) = tt

      prime-base? : ∀ x → Dec (PrimeBase x)
      prime-base? x with enough? x
      ... | inr no = inr (λ { ((e , _) , _) → no e })
      ... | inl e with prime? Part Enough part? enough? xs cover x
      ...   | inr no = inr (λ { (_ , p) → no p })
      ...   | inl p = inl ((e , tidy e) , p)

      outrank : Σ X PrimeBase → Σ X (λ x → PrimeBase x × Prime Better PrimeBase x)
      outrank = minimal Better PrimeBase
        (λ x → λ { (_ , p) → never-self (delta x) (burden x) p })
        (λ x y z → λ { (_ , p) (_ , q) → clear , dominates-trans p q })
        dec prime-base? xs cover
        where
          dec : (x y : X) → Dec (Better x y)
          dec x y with dominates? x y
          ... | inl d = inl (clear , d)
          ... | inr no = inr (λ { (_ , d) → no d })

    progress : Σ X Enough → Σ X Eligible
    progress w with minimal Part Enough irreflexive transitive part? enough? xs cover w
    ... | x , (e , p) with outrank (x , ((e , tidy e) , p))
    ...   | y , (b , best) = y , admit ok b (λ z bz d → best z d bz)

    no-step-means-halt : ¬ (Σ X Eligible) → Halt
    no-step-means-halt no = halt ok clear (λ x e → no (progress (x , e)))

    decide : Outcome
    decide with exists? Enough enough? xs cover
    ... | inl w = inl (progress w)
    ... | inr none = inr (halt ok clear (λ x e → none (x , e)))

  -- Replay on the inherited question type after an actual payment.
  -- This projection forgets any FRESH activations. A real successor
  -- census must separately justify that no new clients are omitted.
  module Inherited (x : X) (a : Eligible x) (l : Live) where
    paid : AcceptS0 (G x)
    paid = to-S0 {x} l (_×_.proj₁ (Eligible.prime-base a))

    Proven : Question → Set
    Proven q = Old q ⊎ Proposal.Fills (offer x) q

    successor : Agenda
    successor = record
      { Question = Question ; kind = kind ; Old = Proven
      ; Missing = λ q → ¬ Proven q ; exclusive = λ q d u → u d }

    paid-clear : Agenda.Clear successor
    paid-clear q with read-known (report q) (_×_.proj₂ (Eligible.checked a) q)
    ... | inl d = inl d
    ... | inr u = inr (AcceptS0.total-discharge paid q u)

    successor-report : Survey successor
    successor-report = record { listed = listed ; report = λ q → disp-derivable (paid-clear q) }

    successor-complete : Survey.Complete successor-report
    successor-complete = _×_.proj₁ (Eligible.checked a) , λ _ → tt

-- Preservation of the combined rule, including ties and halts. The
-- correspondences are total in both directions and may introduce aliases.
-- It is the host's job to reflect the old debt judgments and to justify
-- that the proposed notion of part and the stabilization scale survive.
private
  infix 1 _⇔_
  _⇔_ : Set → Set → Set
  P ⇔ Q = (P → Q) × (Q → P)

  pair : {A B C D : Set} → (A ⇔ B) → (C ⇔ D) → A × C ⇔ B × D
  pair (f , g) (h , k) =
    (λ { (a , c) → f a , h c }) , (λ { (b , d) → g b , k d })

module Invariance {H H′ : Agenda} (s : Survey H) (s′ : Survey H′)
                  (c : Cone H) (c′ : Cone H′)
                  (choices : Recoding (Cone.X c) (Cone.X c′))
                  (tests : Recoding (Cone.Test c) (Cone.Test c′)) where
  module A = Select s c
  module B = Select s′ c′
  module L = Cone c
  module R = Cone c′
  module X = Recoding choices
  module Q = Recoding tests

  record Bridge : Set₁ where
    field
      complete : Survey.Complete s ⇔ Survey.Complete s′
      clear : Agenda.Clear H ⇔ Agenda.Clear H′
      admissible : X.Same (λ x → Proposal.Admissible (L.offer x))
                          (λ y → Proposal.Admissible (R.offer y))
      payable : X.Same (λ x → Agenda.Live H × TotalDischarge (L.G x))
                       (λ y → Agenda.Live H′ × TotalDischarge (R.G y))
      connected : X.Same (λ x → AcceptS0 (L.G x)) (λ y → AcceptS0 (R.G y))
      parts : ∀ x y → X.Match x y → X.Same (λ z → L.Part z x) (λ w → R.Part w y)
      old : Q.Same L.before R.before
      new : ∀ x y → X.Match x y → Q.Same (L.after x) (R.after y)
      cost : ∀ x y → X.Match x y → L.burden x ≡ R.burden y
      threshold : ∀ {U V} i → Q.Same U V → L.Critical U i ⇔ R.Critical V i

  module Transport (b : Bridge) where
    open Bridge b

    gain : ∀ x y → X.Match x y → Q.Same (L.delta x) (R.delta y)
    gain x y m = Q.same-gain old (new x y m)

    opened : X.Same L.Open R.Open
    opened x y m rewrite sym (cost x y m) =
      pair (Q.existence (gain x y m)) (threshold (L.burden x) (gain x y m))

    enough : X.Same A.Enough B.Enough
    enough x y m with admissible x y m | clear | payable x y m | opened x y m
    ... | (a , a′) | (r , r′) | (d , d′) | (g , g′) = f , h
      where
        f : A.Enough x → B.Enough y
        f (A.settle live cl pay) with d (live , pay)
        ... | l , p = B.settle l (a cl) p
        f (A.extend empty cl w) = B.extend (r empty) (a cl) (g w)
        h : B.Enough y → A.Enough x
        h (B.settle live cl pay) with d′ (live , pay)
        ... | l , p = A.settle l (a′ cl) p
        h (B.extend empty cl w) = A.extend (r′ empty) (a′ cl) (g′ w)

    base : X.Same A.Base B.Base
    base x y m with admissible x y m | clear | connected x y m | opened x y m
    ... | (a , a′) | (r , r′) | (d , d′) | (g , g′) = f , h
      where
        f : A.Base x → B.Base y
        f w@(A.settle live _ _ , _) = B.from-S0 {y} (d (A.to-S0 {x} live w))
        f (A.extend empty cl w , _) = B.extend (r empty) (a cl) (g w) , tt
        h : B.Base y → A.Base x
        h w@(B.settle live _ _ , _) = A.from-S0 {x} (d′ (B.to-S0 {y} live w))
        h (B.extend empty cl w , _) = A.extend (r′ empty) (a′ cl) (g′ w) , tt

    prime : X.Same A.PrimeBase B.PrimeBase
    prime x y m = pair (base x y m)
      (X.same-prime {P = L.Part} {P′ = R.Part} parts enough x y m)

    better : ∀ x y → X.Match x y → X.Same (λ z → A.Better z x) (λ w → B.Better w y)
    better x y m z w n rewrite sym (cost x y m) | sym (cost z w n) =
      pair clear (Q.same-dominance {i = L.burden z} {j = L.burden x}
                    (gain z w n) (gain x y m))

    eligible : X.Same A.Eligible B.Eligible
    eligible x y m with complete | prime x y m |
      X.same-prime {P = A.Better} {P′ = B.Better} better prime x y m
    ... | (ok , ok′) | (p , p′) | (r , r′) =
      (λ { (A.admit a e u) → B.admit (ok a) (p e)
          (λ z v d → r (λ w t h → u w h t) z d v) }) ,
      (λ { (B.admit a e u) → A.admit (ok′ a) (p′ e)
          (λ z v d → r′ (λ w t h → u w h t) z d v) })

    halts : A.Halt ⇔ B.Halt
    halts with complete | clear | X.existence enough
    ... | (ok , ok′) | (r , r′) | (f , g) =
      (λ { (A.halt a e u) → B.halt (ok a) (r e)
          (λ y h → u (fst (g (y , h))) (snd (g (y , h)))) }) ,
      (λ { (B.halt a e u) → A.halt (ok′ a) (r′ e)
          (λ x h → u (fst (f (x , h))) (snd (f (x , h)))) })

-- An explicit extension of the production sterile-payment example. Use
-- exactly its obligations, proofs, and dependency relation. In this small
-- model the payment creates no fresh clients. Two independent possible
-- capabilities are offered at the next step. Their existence and the
-- unit burden limit are example inputs, not consequences of the payment.
module ReturnToOpen where
  open ReachableTwoStepCountermodel
  open Split step2-guarded

  audit : Survey history
  audit = record
    { listed = obl-ctx-abs-paid ∷ obl-iface-use ∷ obl-iface-beta ∷ []
    ; report = λ { obl-ctx-abs-paid → disp-derivable tt
                 ; obl-iface-use → disp-underivable tt
                 ; obl-iface-beta → disp-underivable tt } }

  checked : Survey.Complete audit
  checked =
    (λ { obl-ctx-abs-paid → here ; obl-iface-use → there here
       ; obl-iface-beta → there (there here) }) ,
    (λ { obl-ctx-abs-paid → tt ; obl-iface-use → tt ; obl-iface-beta → tt })

  Test : Set
  Test = S1Cap ⊎ Bool

  inherited : Test → Set
  inherited (inl _) = ⊤
  inherited (inr _) = ⊥

  owner : Cone history
  owner = record
    { X = ⊤ ; offer = λ _ → proposal ; Part = λ _ _ → ⊥
    ; Test = Test ; before = inherited ; after = λ _ → inherited
    ; weakening = λ _ _ e → e ; burden = λ _ → 2
    ; Critical = λ _ k → k ≤ 1 }

  paid : Select.Eligible audit owner tt
  paid = Select.advance-debt audit owner checked step2-accept-S0 (λ _ ())

  sterile : ¬ Productive inherited (Cone.after owner tt)
  sterile = rollback (λ _ e → e)

  rejected-by-Splus : ¬ AcceptSPlus step2-guarded step2-jg
  rejected-by-Splus = step2-blocked-Splus

  module Next = Select.Inherited audit owner tt paid (obl-iface-use , tt)
  open Next using (successor; successor-report; successor-complete; paid-clear)

  new-offer : Proposal successor
  new-offer = record
    { Clause = ⊤ ; Paid = λ _ → ⊤ ; Admissible = ⊤
    ; Fills = Next.Proven ; Uses = λ _ _ → ⊥ ; unpaid = λ d _ → d }

  provide : Bool → Test → Set
  provide _ (inl _) = ⊤
  provide b (inr t) = t ≡ b

  cone : Nat → Cone successor
  cone k = record
    { X = Bool ; offer = λ _ → new-offer ; Part = λ _ _ → ⊥
    ; Test = Test ; before = Cone.after owner tt ; after = provide
    ; weakening = λ { _ (inl _) e → e ; _ (inr _) () }
    ; burden = λ _ → k ; Critical = λ _ n → n ≤ 1 }

  novelty : (b : Bool) → Productive inherited (provide b)
  novelty b = inr b , (refl , λ ())

  module Low = Select successor-report (cone 1)
  module High = Select successor-report (cone 2)

  private
    -- Containment forces the rival to offer this very observation.
    incomparable : (x y : Bool) → ¬ Low.Better y x
    incomparable x y (_ , ((inc , le) , no)) with _×_.proj₁ (inc (inr x) (refl , λ ()))
    ... | refl = no ((λ _ e → e) , le)

  either : (b : Bool) → Low.Eligible b
  either b = Low.admit successor-complete
    ((Low.extend paid-clear tt (novelty b , ≤-refl) , tt) , (λ _ ()))
    (λ y _ → incomparable b y)

  cannot-halt : ¬ Low.Halt
  cannot-halt h = Low.stops-exclude-steps h false (either false)

  no-unique-choice : ¬ ((x y : Bool) → Low.Eligible x → Low.Eligible y → x ≡ y)
  no-unique-choice single = distinct (single false true (either false) (either true))
    where
      distinct : false ≡ true → ⊥
      distinct ()

  -- Changing only stabilization burden restores a genuine halt, despite
  -- the very same positive gains on the very same cleared ledger.
  high-burden-halts : High.Halt
  high-burden-halts = High.halt successor-complete paid-clear exhausted
    where
      exhausted : (b : Bool) → ¬ High.Enough b
      exhausted b e with _×_.proj₂ (High.when-clear paid-clear e)
      ... | s≤s ()

-- The bare GuardedStep interface does not assert minimal proofs.
-- A short payment uses just clause false. The bundled payment uses both
-- clauses in its own proof. Usage evidence for every paid clause is true
-- for both, even though the former is a sufficient proper component.
module DemandGap where
  h : Agenda
  h = record
    { Question = ⊤ ; kind = λ _ → c-iface ; Old = λ _ → ⊥
    ; Missing = λ _ → ⊤ ; exclusive = λ _ d _ → d }

  s : Survey h
  s = record { listed = tt ∷ [] ; report = λ _ → disp-underivable tt }

  paid : Bool → Bool → Set
  paid b k = (k ≡ false) ⊎ (b ≡ true)

  make : Bool → Proposal h
  make b = record
    { Clause = Bool ; Paid = paid b ; Admissible = ⊤
    ; Fills = λ _ → ⊤ ; Uses = λ _ k → paid b k
    ; unpaid = λ _ f → f false (inl refl) (inl refl) }

  c : Cone h
  c = record
    { X = Bool ; offer = make ; Part = λ a b → (a ≡ false) × (b ≡ true)
    ; Test = ⊤ ; before = λ _ → ⊥ ; after = λ _ _ → ⊥
    ; weakening = λ _ _ e → e ; burden = λ _ → 1 ; Critical = λ _ _ → ⊥ }
  open Select s c

  connected : (b : Bool) → AcceptS0 (Cone.G c b)
  connected _ = accept-S0 tt tt tt (λ _ _ → tt) (λ _ p → tt , tt , p)

  short-eligible : Eligible false
  short-eligible = advance-debt ((λ _ → here) , (λ _ → tt)) (connected false)
    λ { _ (_ , ()) }

  bundle-blocked : ¬ Eligible true
  bundle-blocked e = _×_.proj₂ (Eligible.prime-base e) false (refl , refl)
    (fst (from-S0 {false} (connected false)))
