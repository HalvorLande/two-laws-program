{-# OPTIONS --safe --cubical --guardedness #-}

module SelectionDepth.Commitment where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
  using (_≃_; compEquiv; idEquiv; invEq; isEquiv; equiv-proof)
open import Cubical.Foundations.Equiv.Properties using ()
  renaming (isEquiv[f∘equivFunA≃B]→isEquiv[f] to cancel-before
           ; isEquiv[equivFunA≃B∘f]→isEquiv[f] to cancel-after)
open import Cubical.Foundations.HLevels using (isPropΠ; isProp→; isPropΣ; isContrΣ)
open import Cubical.Foundations.Univalence using (ua)
open import Cubical.Data.Bool using (Bool; false; true; not; notEquiv; not≢const)
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Empty using (⊥; isProp⊥) renaming (rec to absurd)
open import Cubical.Data.Unit using (Unit; tt; isPropUnit)
open import Cubical.Data.Sigma using (_×_; Σ≡Prop; Σ-contractSnd; fiberProjEquiv)
open import SelectionDepth.Closure using (Rule; Process)
open import SelectionDepth.Alignment

-- This is a test policy, not an axiom of the foundations paper.
-- Every proposal is atomic and sufficient. Prefer a uniform zero
-- initialization when possible. Otherwise all alternatives tie.
module At (h : Site) where
  d = fst h
  X = Carrier h
  Binary = Seal d

  Zero : Maps d → Type₀
  Zero f = (x : X) → f x ≡ false

  policy : Rule (Maps d)
  Rule.Ready policy _ = Unit
  Rule.Better policy g f = Zero g × (Zero f → ⊥)

  open Rule policy

  UnaryWin = Eligible (λ f → f)
  init : Maps d
  init _ = false

  default-win : UnaryWin init
  default-win = tt , λ _ rival → snd (snd rival) (λ _ → refl)

  determined : (f : Maps d) → UnaryWin f → init ≡ f
  determined f w = funExt λ x → force (f x) (λ p → snd w init
    (tt , (λ _ → refl) , (λ z → not≢const false (sym p ∙ z x))))
    where
    force : (b : Bool) → (b ≡ true → ⊥) → false ≡ b
    force false _ = refl
    force true no = absurd (no refl)

  unary-unique : isContr (Steps (λ f → f))
  unary-unique = (init , default-win) , λ { (f , w) →
    Σ≡Prop (λ _ → isPropΣ isPropUnit (λ _ → isPropΠ (λ _ → isProp→ isProp⊥)))
           (determined f w) }

  -- The same square eliminates the only dominant rival everywhere.
  excludes : (a : Binary) → Zero (fst a) → ⊥
  excludes a z =
    let x = fst (fst (unique-origin h a))
    in not≢const false (cong not (sym (z x)) ∙ snd a x ∙ z (snd d x))

  binary-rule : Rule Binary
  Rule.Ready binary-rule a = Ready (fst a)
  Rule.Better binary-rule b a = Better (fst b) (fst a)

  binary-win : (a : Binary) → Rule.Eligible binary-rule (λ b → b) a
  binary-win a = tt , λ b rival → excludes b (fst (snd rival))

  loses-before : (a : Binary) → UnaryWin (fst a) → ⊥
  loses-before a w = snd w init (tt , (λ _ → refl) , excludes a)

  Wins = Rule.Steps binary-rule (λ b → b)

  -- Forgetting the proof of victory leaves exactly the alignment.
  winners : Wins ≃ Binary
  winners = Σ-contractSnd λ a → binary-win a ,
    isPropΣ isPropUnit (λ _ → isPropΠ (λ _ → isProp→ isProp⊥)) (binary-win a)

  -- Allow arbitrary extra obligations, even empty or branching ones.
  -- Exactly when is specifying an origin sufficient, with no residual
  -- choice, for the entire proof-relevant winning step?
  module Residual (T : Binary → Type₀) where
    Detailed = Σ Binary T
    forget : Detailed → Binary
    forget = fst

    Certified = Rule.Steps binary-rule forget
    read : Certified → X
    read w = fst (origins h) (forget (fst w))

    -- Every lift of every binary seal still wins, whether or not
    -- the other seal has any lifts. This uses the actual ranking.
    underlying : Certified ≃ Detailed
    underlying = Σ-contractSnd λ v →
      let proof = Rule.promote binary-rule forget (forget v) (binary-win (forget v))
      in proof , isPropΣ isPropUnit
           (λ _ → isPropΠ (λ _ → isProp→ isProp⊥)) proof

    sufficient : (∀ a → isContr (T a)) → isEquiv read
    sufficient c = snd (compEquiv underlying (compEquiv (Σ-contractSnd c) (origins h)))

    necessary : isEquiv read → (a : Binary) → isContr (T a)
    necessary exact a =
      subst isContr (sym (ua (fiberProjEquiv Binary T a))) (equiv-proof projects a)
      where
      projects : isEquiv forget
      projects = cancel-before forget underlying
        (cancel-after (λ w → forget (fst w)) (origins h) exact)

  -- Integration records the selected f. The next admissible response
  -- must name its zero. Nothing else is needed to resolve that request.
  data History : Type₀ where
    start : History
    named : Binary → History
    answered : (a : Binary) → Origin d a → History

  Public : History → Type₀
  Public start = Binary
  Public (named a) = Origin d a
  Public (answered _ _) = ⊥

  forced-next : (a : Binary) → isContr (Public (named a))
  forced-next = unique-origin h

  ties : {A : Type₀} → Rule A
  Rule.Ready ties _ = Unit
  Rule.Better ties _ _ = ⊥

  system : Process History
  Process.Public system = Public
  Process.rule system start = binary-rule
  Process.rule system (named _) = ties
  Process.rule system (answered _ _) = ties
  Process.seal system start a = named a
  Process.seal system (named a) x = answered a x
  Process.seal system (answered _ _) ()

-- Higher trace is an explicit parameter. Nothing about finiteness
-- provides its contraction. Instantiate at each k ≥ 2 with the total
-- fiber of restriction to the binary cone.
module Completion (Tail : (h : Site) → Seal (fst h) → Type₀)
                  (closed : ∀ h a → isContr (Tail h a)) where
  module Stage (h : Site) where
    open At h

    Cone : History → Type₀
    Cone start = Σ Binary (Tail h)
    Cone (named a) = Origin d a
    Cone (answered _ _) = ⊥

    restriction : (p : History) → Cone p ≃ Public p
    restriction start = Σ-contractSnd (closed h)
    restriction (named a) = idEquiv (Origin d a)
    restriction (answered _ _) = idEquiv ⊥

    module Runs = Process.Compare system Cone restriction
    open Runs public using (histories)

    module Extra = Residual (Tail h)
    FullWins = Extra.Certified

    -- The classification includes the victory proof and all higher trace.
    classification : FullWins ≃ X
    classification = Extra.read , Extra.sufficient (closed h)

  -- Any further context enabling a choice supplies precisely a point
  -- in the sense of mutual conversion. The context can contain more.
  module WithData (D : Site → Type₀) where
    read : ((h : Site) → D h → Stage.FullWins h) → (h : Site) → D h → Carrier h
    read pick h x = fst (Stage.classification h) (pick h x)

    write : ((h : Site) → D h → Carrier h) → (h : Site) → D h → Stage.FullWins h
    write mark h x = invEq (Stage.classification h) (mark h x)

  no-uniform-winner : ((h : Site) → Stage.FullWins h) → ⊥
  no-uniform-winner pick = no-origin λ h → fst (Stage.classification h) (pick h)

-- A concrete family of higher traces. Each field adds a free endpoint
-- together with a dependent path. Subsequent fields may depend on both.
-- This small grammar does not cover arbitrary prescribed boundaries.
data Telescope : ℕ → Type₁ where
  done : Telescope zero
  extend : {n : ℕ} (P : I → Type₀) (base : P i0) →
           (singlP P base → Telescope n) → Telescope (suc n)

Realize : {n : ℕ} → Telescope n → Type₀
Realize done = Unit
Realize (extend P x rest) = Σ[ y ∈ singlP P x ] Realize (rest y)

close : {n : ℕ} (t : Telescope n) → isContr (Realize t)
close done = tt , isPropUnit tt
close (extend P x rest) = isContrΣ (isContrSinglP P x) (λ y → close (rest y))

module FreeEnds {n : ℕ} (fields : (h : Site) → Seal (fst h) → Telescope n) =
  Completion (λ h a → Realize (fields h a)) (λ h a → close (fields h a))

-- For instance, transport the chosen map on the target side only.
-- Prescribing the endpoint to be the same map would change the problem.
example : (h : Site) → Seal (fst h) → Telescope 1
example h a = extend (λ i → Carrier h → ua notEquiv i) (fst a) (λ _ → done)

module Example = FreeEnds example
