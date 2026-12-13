{-# OPTIONS --safe --without-K #-}

module Wall1.SectionProbe where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Unit using (⊤; tt)
open import LawV2.SelfContainmentGenerativity using (⊥)
open import Wall1.FirstStep using (Contraction)

-- The public language need only license small constants and fiberwise
-- arrow families. In particular no identity family, sum, or quantified
-- family of all predicates is submitted as a motive. The metatheory uses
-- propositional equality. No function extensionality is assumed.

private
  id : {X : Set} → X → X
  id v = v

  infixr 9 _∘_
  _∘_ : {X Y Z : Set} → (Y → Z) → (X → Y) → X → Z
  (g ∘ f) v = g (f v)

  sym : {X : Set} {x y : X} → x ≡ y → y ≡ x
  sym refl = refl

  infixr 3 _∙_
  _∙_ : {X : Set} {x y z : X} → x ≡ y → y ≡ z → x ≡ z
  refl ∙ q = q

  cong : {X Y : Set} (f : X → Y) {x y : X} → x ≡ y → f x ≡ f y
  cong f refl = refl

  compose-eq : {X Y Z : Set} {g g′ : Y → Z} {f f′ : X → Y} →
               g ≡ g′ → f ≡ f′ → g ∘ f ≡ g′ ∘ f′
  compose-eq refl refl = refl

  move : {A : Set} (P : A → Set) {x y : A} → x ≡ y → P x → P y
  move P refl v = v

  cancel : {A : Set} {x y : A} (p : x ≡ y) → (sym p ∙ p) ≡ refl
  cancel refl = refl

  section-move : {A : Set} {x y : A} (P : A → Set) (s : (z : A) → P z)
                 (p : x ≡ y) → move P p (s x) ≡ s y
  section-move P s refl = refl

module Owner (A : Set) (a : A) (Public : (A → Set) → Set₁) where
  record Family : Set₁ where
    constructor family
    field
      at : A → Set
      licensed : Public at
  open Family

  Ev : Family → Set
  Ev P = at P a

  Sec : Family → Set
  Sec P = (x : A) → at P x

  Hom : Family → Family → Set
  Hom P Q = (x : A) → at P x → at Q x

  record Seed : Set₁ where
    field
      constants : (X : Set) → Public (λ _ → X)
      arrows : (P Q : Family) → Public (λ x → at P x → at Q x)

    Δ : Set → Family
    Δ X = family (λ _ → X) (constants X)

    _⇒_ : Family → Family → Family
    P ⇒ Q = family (λ x → at P x → at Q x) (arrows P Q)

    field
      extend : (P : Family) → Ev P → Sec P
      β : (P : Family) (v : Ev P) → extend P v a ≡ v

  Separates : Set₁
  Separates = (P : Family) (s t : Sec P) → s a ≡ t a → (x : A) → s x ≡ t x

  record Basis : Set₁ where
    field seed : Seed
    open Seed seed public
    field
      -- Naturality only for maps out of the constant singleton.
      probe : (P : Family) (h : Hom (Δ ⊤) P) (x : A) →
              extend P (h a tt) x ≡ h x (extend (Δ ⊤) tt x)

  -- For a given split evaluator the probe condition is exactly
  -- separation of sections by point evaluation.
  from-separation : Seed → Separates → Basis
  Basis.seed (from-separation s sep) = s
  Basis.probe (from-separation s sep) P h x =
    sep P (extend P (h a tt)) (λ y → h y (extend (Δ ⊤) tt y))
      (β P (h a tt) ∙ sym (cong (h a) (β (Δ ⊤) tt))) x
    where open Seed s

  -- For a full family of maps, even the single constant probe Δ A
  -- sees the gap between x and a. Equality is in the metatheory.
  contraction : (c : Public (λ _ → A)) → Separates → Contraction A a
  contraction c sep = sep (family (λ _ → A) c) (λ _ → a) id refl

  separates-contraction : Contraction A a → Separates
  separates-contraction h P s t eq x =
    sym (section-move (at P) s (h x)) ∙ cong (move (at P) (h x)) eq ∙
    section-move (at P) t (h x)

  -- Exact small test for completing the *same* seed. It checks the
  -- constant and variable sections of one licensed family. These are
  -- open equations over x, not samples at selected closed points.
  record OwnerTest (s : Seed) : Set where
    open Seed s
    field
      fixed : (x : A) → extend (Δ A) a x ≡ a
      varying : (x : A) → extend (Δ A) a x ≡ x

  necessary : (b : Basis) → OwnerTest (Basis.seed b)
  OwnerTest.fixed (necessary b) = Basis.probe b (Basis.Δ b A) (λ _ _ → a)
  OwnerTest.varying (necessary b) = Basis.probe b (Basis.Δ b A) (λ x _ → x)

  sufficient : (s : Seed) → OwnerTest s → Basis
  sufficient s p = from-separation s
    (separates-contraction (λ x → sym (OwnerTest.fixed p x) ∙ OwnerTest.varying p x))

  same-seed : (s : Seed) (p : OwnerTest s) → Basis.seed (sufficient s p) ≡ s
  same-seed _ _ = refl

  -- Nonvacuity: for any given family licenses and contracted owner
  -- one can build a semantic seed by external equality elimination.
  from-contraction :
    ((X : Set) → Public (λ _ → X)) →
    ((P Q : Family) → Public (λ x → at P x → at Q x)) →
    Contraction A a → Basis
  from-contraction cs hs h = from-separation s (separates-contraction h)
    where
      s : Seed
      Seed.constants s = cs
      Seed.arrows s = hs
      Seed.extend s P v x = move (at P) (sym (h a) ∙ h x) v
      Seed.β s P v = cong (λ p → move (at P) p v) (cancel (h a))

  module Derive (b : Basis) where
    open Basis b public

    η : (P : Family) (s : Sec P) (x : A) → extend P (s a) x ≡ s x
    η P s = probe P (λ x _ → s x)

    determined : Separates
    determined P s t e x =
      sym (η P s x) ∙ cong (λ v → extend P v x) e ∙ η P t x

    owner-contracts : Contraction A a
    owner-contracts = contraction (constants A) determined

    natural : (P Q : Family) (h : Hom P Q) (v : Ev P) (x : A) →
              extend Q (h a v) x ≡ h x (extend P v x)
    natural P Q h v = determined Q (extend Q (h a v)) (λ x → h x (extend P v x))
      (β Q (h a v) ∙ sym (cong (h a) (β P v)))

    -- Evaluation is fully faithful. Function equalities at a are β
    -- instances for arrow-valued motives, not pointwise-to-path coercions.
    lift : (P Q : Family) → (Ev P → Ev Q) → Hom P Q
    lift P Q = extend (P ⇒ Q)

    eval-lift : (P Q : Family) (g : Ev P → Ev Q) → lift P Q g a ≡ g
    eval-lift P Q = β (P ⇒ Q)

    lift-eval : (P Q : Family) (f : Hom P Q) (x : A) → lift P Q (f a) x ≡ f x
    lift-eval P Q = η (P ⇒ Q)

    unique : (P Q : Family) (g : Ev P → Ev Q) (f : Hom P Q) →
             g ≡ f a → (x : A) → lift P Q g x ≡ f x
    unique P Q g f eq = determined (P ⇒ Q) (lift P Q g) f (eval-lift P Q g ∙ eq)

    lift-id : (P : Family) (x : A) → lift P P id x ≡ id
    lift-id P = lift-eval P P (λ _ → id)

    lift-comp : (P Q R : Family) (g : Ev Q → Ev R) (f : Ev P → Ev Q) (x : A) →
                lift P R (g ∘ f) x ≡ lift Q R g x ∘ lift P Q f x
    lift-comp P Q R g f = unique P R (g ∘ f) (λ x → lift Q R g x ∘ lift P Q f x)
      (sym (compose-eq (eval-lift Q R g) (eval-lift P Q f)))

    -- Naturality in both arguments at once. Evaluation commutes with
    -- pre- and postcomposition by definition.
    lift-square : (P′ P Q Q′ : Family) (pre : Hom P′ P) (post : Hom Q Q′)
                  (g : Ev P → Ev Q) (x : A) →
                  lift P′ Q′ (post a ∘ g ∘ pre a) x ≡ post x ∘ lift P Q g x ∘ pre x
    lift-square P′ P Q Q′ pre post g =
      unique P′ Q′ (post a ∘ g ∘ pre a) (λ x → post x ∘ lift P Q g x ∘ pre x)
        (sym (cong (λ f → post a ∘ f ∘ pre a) (eval-lift P Q g)))

    -- Ev ⊣ Δ and Δ ⊣ Ev, respectively. Both inverse transposes
    -- specialize one lift. The other direction in both cases is f ↦ f a.
    left : (P : Family) (Y : Set) → (Ev P → Y) → Hom P (Δ Y)
    left P Y = lift P (Δ Y)

    right : (X : Set) (Q : Family) → (X → Ev Q) → Hom (Δ X) Q
    right X Q = lift (Δ X) Q

    unit : (P : Family) → Hom P (Δ (Ev P))
    unit P = left P (Ev P) id

    counit : (P : Family) → Hom (Δ (Ev P)) P
    counit P = right (Ev P) P id

    unit-ev : (P : Family) → unit P a ≡ id
    unit-ev P = eval-lift P (Δ (Ev P)) id

    counit-ev : (P : Family) → counit P a ≡ id
    counit-ev P = eval-lift (Δ (Ev P)) P id

    unit-Δ : (X : Set) (x : A) → unit (Δ X) x ≡ id
    unit-Δ X = lift-id (Δ X)

    counit-Δ : (X : Set) (x : A) → counit (Δ X) x ≡ id
    counit-Δ X = lift-id (Δ X)

    counit-unit : (P : Family) (x : A) → counit P x ∘ unit P x ≡ id
    counit-unit P x = sym (lift-comp P (Δ (Ev P)) P id id x) ∙ lift-id P x

    unit-counit : (P : Family) (x : A) → unit P x ∘ counit P x ≡ id
    unit-counit P x =
      sym (lift-comp (Δ (Ev P)) P (Δ (Ev P)) id id x) ∙ lift-id (Δ (Ev P)) x

    factor : (P Q : Family) (g : Ev P → Ev Q) (x : A) →
             lift P Q g x ≡ counit Q x ∘ g ∘ unit P x
    factor P Q g = unique P Q g (λ x → counit Q x ∘ g ∘ unit P x)
      (sym (compose-eq (counit-ev Q) (compose-eq refl (unit-ev P))))

    -- Thus both transposes respect ordinary pointwise Hom equality too.
    lift-respects : (P Q : Family) (g h : Ev P → Ev Q) → ((v : Ev P) → g v ≡ h v) →
                    (x : A) (v : at P x) → lift P Q g x v ≡ lift P Q h x v
    lift-respects P Q g h eq x v =
      cong (λ f → f v) (factor P Q g x) ∙
      cong (counit Q x) (eq (unit P x v)) ∙
      sym (cong (λ f → f v) (factor P Q h x))

    -- Reindexing the base never changes the owner. A single basis
    -- applies pointwise to families above arbitrary environments.
    lift-over : {Γ : Set} (P Q : Γ → Family) →
                ((γ : Γ) → Ev (P γ) → Ev (Q γ)) → (γ : Γ) → Hom (P γ) (Q γ)
    lift-over P Q g γ = lift (P γ) (Q γ) (g γ)

    base-change : {Γ D : Set} (σ : D → Γ) (P Q : Γ → Family)
                  (g : (γ : Γ) → Ev (P γ) → Ev (Q γ)) (d : D) (x : A) →
                  lift-over (λ z → P (σ z)) (λ z → Q (σ z)) (λ z → g (σ z)) d x ≡
                  lift-over P Q g (σ d) x
    base-change σ P Q g d x = refl

-- Positive control at an actual singleton with all families licensed.
module Singleton where
  data Permit : Set₁ where
    grant : Permit

  open Owner ⊤ tt (λ _ → Permit)

  example : Basis
  example = from-contraction (λ _ → grant) (λ _ _ → grant) (λ { tt → refl })

-- Countermodel to deriving the probe from β and arrow closure alone.
-- The public families on two points have equal endpoint types. Every
-- such family has a split evaluator, but sections can differ at true.
module TwoPoints where
  EqualEnds : (Bool → Set) → Set₁
  EqualEnds P = P false ≡ P true

  open Owner Bool false EqualEnds
  open Family

  private
    arrow-path : {X X′ Y Y′ : Set} → X ≡ X′ → Y ≡ Y′ → (X → Y) ≡ (X′ → Y′)
    arrow-path refl refl = refl

    change : {X Y : Set} → X ≡ Y → X → Y
    change refl v = v

    distinct : false ≡ true → ⊥
    distinct ()

  split : Seed
  Seed.constants split X = refl
  Seed.arrows split P Q = arrow-path (licensed P) (licensed Q)
  Seed.extend split P v false = v
  Seed.extend split P v true = change (licensed P) v
  Seed.β split P v = refl

  no-probe : Basis → ⊥
  no-probe b = distinct (Derive.owner-contracts b true)
