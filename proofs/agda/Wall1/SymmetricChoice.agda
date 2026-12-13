{-# OPTIONS --safe --cubical --guardedness #-}

module Wall1.SymmetricChoice where

-- External recodings act on answers. Turning their graph into paths in
-- the base does not by itself identify answers in a fiber. The graph is
-- free: any relations among its walks would be extra coherence tests.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; compEquiv; equivΠCod; invEq; propBiimpl→Equiv)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Foundations.Path using (PathP≃Path; compPathlEquiv)
open import Cubical.Foundations.Univalence using (ua; uaβ)
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Data.Sigma using (Σ-cong-equiv-fst; Σ-cong-equiv-snd; Σ≡Prop)
open import Cubical.Functions.Fibration using (fiberEquiv)
open import Cubical.Data.Bool.Base using (Bool; true; false; not)
open import Cubical.Data.Bool.Properties using (notEquiv; false≢true)
open import Cubical.Data.Unit.Base using (Unit; tt)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.HITs.PropositionalTruncation.Base using (∥_∥₁; ∣_∣₁; squash₁)
import Cubical.HITs.PropositionalTruncation.Properties as PT
import Wall1.FreeComparison as Free

module Graph {V E : Type₀} (s t : E → V) where
  module G = Free.Graph s t
  open G public using () renaming (C to Real; keep to at; link to track)

  Section : (Real → Type₀) → Type₀
  Section P = (z : Real) → P z

  open G.Universal public using () renaming (fill to paste; universal to exact)

  module Labels (C : V → Type₀) (act : (e : E) → C (s e) ≃ C (t e)) where
    module Labeled = G.Labeled C act
    open Labeled public using (Compatible) renaming (family to display)

    External = Σ ((v : V) → C v) Compatible

    -- This equivalence retains the proofs along each edge, even for
    -- higher fibers. No paths between old answers have been adjoined.
    descent : Section display ≃ External
    descent = compEquiv (exact display)
      (Σ-cong-equiv-snd λ x → equivΠCod λ e →
        compEquiv (PathP≃Path (λ i → ua (act e) i) (x (s e)) (x (t e)))
                  (compPathlEquiv (sym (uaβ (act e) (x (s e))))))

    -- Explicit inverse direction with a judgmental rule at vertices.
    realize : External → Section display
    realize b = Labeled.extend (fst b) (snd b)

    -- Fix a local answer at every vertex, including the witness that
    -- the section realizes that answer. Its space of extensions is
    -- equivalent to the space of comparisons on the edges.
    Based : ((v : V) → C v) → Type₀
    Based x = Σ[ f ∈ Section display ] ((λ v → f (at v)) ≡ x)

    based : (x : (v : V) → C v) → Based x ≃ Compatible x
    based x = compEquiv
      (Σ-cong-equiv-fst {B = λ b → fst b ≡ x} descent)
      (fiberEquiv Compatible x)

    module Compare (A : V → Type₀) (α : (e : E) → A (s e) ≃ A (t e))
                   (q : (v : V) → A v → C v)
                   (square : (e : E) (a : A (s e)) →
                     fst (act e) (q (s e) a) ≡ q (t e) (fst (α e) a)) where
      -- An exact characterization, with no truncation or set assumption.
      -- The comparison relates two images in the *target* vertex fiber.
      relative : (x : (v : V) → A v) →
        Based (λ v → q v (x v)) ≃
        ((e : E) → q (t e) (fst (α e) (x (s e))) ≡ q (t e) (x (t e)))
      relative x = compEquiv (based (λ v → q v (x v)))
        (equivΠCod λ e → compPathlEquiv (sym (square e (x (s e)))))

-- A family of recodings with a specified transitive orbit. A section
-- realizing one old answer forces the whole orbit to have equal images.
-- For a non-transitive action the same argument applies to that orbit.
module Transitive {G A Y : Type₀} (α : G → A ≃ A) (σ : G → Y ≃ Y)
                  (q : A → Y)
                  (square : (g : G) (a : A) → fst (σ g) (q a) ≡ q (fst (α g) a))
                  (x : A) (reach : (a : A) → Σ[ g ∈ G ] (fst (α g) x ≡ a)) where
  module B = Graph {Unit} {G} (λ _ → tt) (λ _ → tt)
  module L = B.Labels (λ _ → Y) σ
  module R = L.Compare (λ _ → A) α (λ _ → q) square

  SupportedAt = L.Based (λ _ → q x)

  collapse : SupportedAt → (a : A) → q a ≡ q x
  collapse s a = cong q (sym (snd (reach a))) ∙
    fst (R.relative (λ _ → x)) s (fst (reach a))

  build : ((a : A) → q a ≡ q x) → SupportedAt
  build c = invEq (R.relative (λ _ → x)) (λ g → c (fst (α g) x))

-- General bases, including relations among the recodings. For set
-- fibers all higher compatibility is automatic. We need a *mere* cover
-- and compatibility for every path on each overlap. This theorem does
-- not give a finite enumeration or a decision procedure for those paths.
module Covered {V B : Type₀} (u : V → B)
               (covers : (b : B) → ∥ Σ[ v ∈ V ] (u v ≡ b) ∥₁)
               (P : B → Type₀) (sets : (b : B) → isSet (P b))
               (x : (v : V) → P (u v)) where
  Extension = Σ[ f ∈ ((b : B) → P b) ] ((v : V) → f (u v) ≡ x v)
  Compatible = (v w : V) → (p : u v ≡ u w) → subst P p (x v) ≡ x w

  private
    move : (f : (b : B) → P b) {v : V} {b : B} (p : u v ≡ b) →
           f (u v) ≡ x v → subst P p (x v) ≡ f b
    move f p h = cong (subst P p) (sym h) ∙ fromPathP (λ i → f (p i))

    Hit : (b : B) → P b → Type₀
    Hit b y = ∥ Σ[ v ∈ V ] (Σ[ p ∈ (u v ≡ b) ] (subst P p (x v) ≡ y)) ∥₁

    agree : Compatible → (v w : V) {b : B} (p : u v ≡ b) (q : u w ≡ b) →
            subst P p (x v) ≡ subst P q (x w)
    agree c v w p q =
      J (λ z r → (s : u v ≡ z) → subst P s (x v) ≡ subst P r (x w))
        (λ s → c v w s ∙ sym (substRefl {B = P} (x w))) q p

    unique : Compatible → (b : B) → isProp (Σ (P b) (Hit b))
    unique c b (y , r) (z , s) = Σ≡Prop (λ _ → squash₁)
      (PT.rec2 (sets b y z)
        (λ { (v , p , h) (w , q , k) → sym h ∙ agree c v w p q ∙ k }) r s)

    glue : Compatible → (b : B) → Σ (P b) (Hit b)
    glue c b = PT.rec (unique c b)
      (λ { (v , p) → subst P p (x v) , ∣ v , p , refl ∣₁ }) (covers b)

    single : isProp Extension
    single (f , h) (g , k) = Σ≡Prop (λ _ → isPropΠ (λ v → sets (u v) _ _))
      (funExt λ b → PT.rec (sets b (f b) (g b))
        (λ { (v , p) → sym (move f p (h v)) ∙ move g p (k v) }) (covers b))

  restrict : Extension → Compatible
  restrict (f , h) v w p = move f p (h v) ∙ h w

  extend : Compatible → Extension
  extend c = (λ b → fst (glue c b)) , λ v →
    cong fst (unique c (u v) (glue c (u v))
      (x v , ∣ v , refl , substRefl {B = P} (x v) ∣₁))

  descent : Extension ≃ Compatible
  descent = propBiimpl→Equiv single
    (isPropΠ λ _ → isPropΠ λ w → isPropΠ λ _ → sets (u w) _ _) restrict extend

-- A stabilizer of the input acts on its candidate answers.
module One = Graph {Unit} {Unit} (λ _ → tt) (λ _ → tt)

module Loop (Y : Type₀) (σ : Y ≃ Y) where
  module L = One.Labels (λ _ → Y) (λ _ → σ)
  Choice = One.Section L.display

  value : Choice → Y
  value f = f (One.at tt)

  fixed : (f : Choice) → fst σ (value f) ≡ value f
  fixed f = snd (fst L.descent f) tt

  choose : (y : Y) → fst σ y ≡ y → Choice
  choose y p = L.realize ((λ _ → y) , λ _ → p)

module Binary = Loop Bool notEquiv

no-fixed : (b : Bool) → not b ≡ b → ⊥
no-fixed true p = false≢true p
no-fixed false p = false≢true (sym p)

no-choice : Binary.Choice → ⊥
no-choice f = no-fixed (Binary.value f) (Binary.fixed f)

-- The external swap *already* produces a path in the dependent total.
-- Projecting along the input loop differs from lying in one fiber.
Total = Σ One.Real Binary.L.display

crossing : Path Total (One.at tt , false) (One.at tt , true)
crossing i = One.track tt i , w i
  where
    w : PathP (λ j → Binary.L.display (One.track tt j)) false true
    w = toPathP (uaβ notEquiv false)

no-vertical : Path (Binary.L.display (One.at tt)) false true → ⊥
no-vertical = false≢true

-- Even an arbitrary new base cannot support this choice if it retains
-- just one loop with the same action and a readable binary answer.
obstruction : {B : Type₀} (P : B → Type₀) (b : B) (p : b ≡ b)
  (read : P b → Bool)
  (flip : (x : P b) → read (subst P p x) ≡ not (read x)) →
  ((z : B) → P z) → ⊥
obstruction P b p read flip f = no-fixed (read (f b))
  (sym (flip (f b)) ∙ cong read (fromPathP (λ i → f (p i))))

-- The input has a locally inhabited family of answers. The offer retains
-- both alternatives. Neither inhabitance nor an offer supplies a selector.
available : (z : One.Real) → ∥ Binary.L.display z ∥₁
available = One.paste (λ z → ∥ Binary.L.display z ∥₁)
  ((λ _ → ∣ false ∣₁) , λ _ → toPathP (squash₁ _ _))

offer : (z : One.Real) → Binary.L.display z → Type₀
offer z x = Unit

-- Changing the answers. The commuting square is required for the
-- comparison q, so that it preserves what the input recoding does.
module Relative (Y : Type₀) (σ : Y ≃ Y) (q : Bool → Y)
                (commute : (b : Bool) → fst σ (q b) ≡ q (not b)) where
  open Loop Y σ

  Supported = Σ[ f ∈ Choice ] (Σ[ b ∈ Bool ] (q b ≡ value f))

  -- The old representative is needed at one chart only. Asking for it
  -- coherently over the entire base would already contradict no-choice.
  necessary : Supported → q false ≡ q true
  necessary (f , b , r) = orient b
    (r ∙ sym (fixed f) ∙ cong (fst σ) (sym r) ∙ commute b)
    where
      orient : (x : Bool) → q x ≡ q (not x) → q false ≡ q true
      orient false p = p
      orient true p = sym p

  sufficient : q false ≡ q true → Supported
  sufficient p = choose (q false) (commute false ∙ sym p) , false , refl

  MereSupport = Σ[ f ∈ Choice ] ∥ Σ[ b ∈ Bool ] (q b ≡ value f) ∥₁

  merely : MereSupport → ∥ q false ≡ q true ∥₁
  merely (f , hit) = PT.map (λ w → necessary (f , w)) hit

  for-sets : isSet Y → MereSupport → q false ≡ q true
  for-sets h m = PT.rec (h _ _) (λ p → p) (merely m)

  no-readback : (read : Y → Bool) → ((b : Bool) → read (q b) ≡ b) →
                Supported → ⊥
  no-readback read old f = false≢true
    (sym (old false) ∙ cong read (necessary f) ∙ old true)

-- For set-valued observations with trivial target action, a unit
-- quotient represents precisely the invariant observations.
module Orbit (X : Type₀) (h : isSet X) where
  Invariant = Σ[ g ∈ (Bool → X) ] ((b : Bool) → g (not b) ≡ g b)

  pull : (Unit → X) → Invariant
  pull f = (λ _ → f tt) , λ _ → refl

  factor : Invariant → Unit → X
  factor w _ = fst w false

  recover : (w : Invariant) → pull (factor w) ≡ w
  recover w = Σ≡Prop (λ _ → isPropΠ (λ _ → h _ _))
                     (funExt λ { false → refl ; true → snd w true })

  universal : (Unit → X) ≃ Invariant
  universal = isoToEquiv (iso pull factor recover (λ _ → refl))

-- A larger output can contain a fixed answer outside the old image,
-- such as an undifferentiated offer of both alternatives.
module Extended where
  data Answer : Type₀ where
    old : Bool → Answer
    both : Answer

  swap : Answer → Answer
  swap (old x) = old (not x)
  swap both = both

  twice : (x : Answer) → swap (swap x) ≡ x
  twice (old false) = refl
  twice (old true) = refl
  twice both = refl

  σ : Answer ≃ Answer
  σ = isoToEquiv (iso swap swap twice twice)

  module Out = Loop Answer σ
  module R = Relative Answer σ old (λ _ → refl)

  executable : Out.Choice
  executable = Out.choose both refl

  -- This left inverse witnesses separation. It is not equivariant.
  read : Answer → Bool
  read (old b) = b
  read both = false

  separated : old false ≡ old true → ⊥
  separated p = false≢true (cong read p)

  outside : R.Supported → ⊥
  outside = R.no-readback read (λ _ → refl)

-- Alternative change: retain the output and equip the *input* with
-- a tag that moves with the recoding. Neither selector descends along
-- forgetting that data, since that would give Binary.Choice.
module Tagged where
  module G = Graph {Bool} {Bool} (λ b → b) not
  module L = G.Labels (λ _ → Bool) (λ _ → notEquiv)

  follow oppose : G.Section L.display
  follow = L.realize ((λ b → b) , λ _ → refl)
  oppose = L.realize (not , λ _ → refl)

  distinct : follow ≡ oppose → ⊥
  distinct p = false≢true (λ i → p i (G.at false))
