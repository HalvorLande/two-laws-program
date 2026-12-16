{-# OPTIONS --safe --without-K #-}

-- Pointwise interderivability of four contextual operations.  Each
-- operation takes evidence as an input.  None returns an object arrow,
-- quantifies over an object function space or reflects a comparison
-- into equality.  The only equality used by the two η tests is Compute.
module Wall1.ReturnEta where

open import Agda.Primitive using (Level; _⊔_)
open import Agda.Builtin.Equality using (_≡_; refl)

private
  variable
    a b c : Level
    X : Set a
    u v w : X

rev : u ≡ v → v ≡ u
rev refl = refl

cast : (D : X → Set b) → u ≡ v → D u → D v
cast D refl d = d

private

  infixr 2 _∙_
  _∙_ : u ≡ v → v ≡ w → u ≡ w
  refl ∙ q = q

  map : {Y : Set b} (f : X → Y) → u ≡ v → f u ≡ f v
  map f refl = refl

  cancel : (D : X → Set b) (p : u ≡ v) (d : D v) →
           cast D p (cast D (rev p) d) ≡ d
  cancel D refl d = refl

-- A code need not denote an arbitrary Agda type.  In particular, there
-- is no closure assumption on codes under implication, identity or sums.
-- The three admission predicates restrict the motives, sections and
-- dependent tests.  This permits a directed interpretation in which
-- antitone operations are absent.  Earlier parameters are held fixed.
module Scope {c a b : Level} (Code : Set c) (El : Code → Set a)
             (unit : Code) (pt : El unit)
             (Admit : (El unit → Code) → Set b)
             (Body : (A : El unit → Code) → ((z : El unit) → El (A z)) → Set b)
             (Test : (A : El unit → Code) → ((z : El unit) → El (A z) → Code) → Set b)
             where

  U = El unit
  Δ : U → Code
  Δ _ = unit

  id constant : U → U
  id z = z
  constant z = pt

  record Rules : Set (c ⊔ a ⊔ b) where
    field
      base : Admit Δ
      var : Body Δ id
      point : Body Δ constant
      ignore : ∀ P → Admit P → Test Δ (λ _ → P)
      graph : ∀ A → Admit A → ∀ f → Body A f →
              ∀ Q → Test A Q → Admit (λ z → Q z (f z))
      E : ∀ A → Admit A → El (A pt) → (z : U) → El (A z)
      section : ∀ A h v → Body A (E A h v)
      β : ∀ A h v → E A h v pt ≡ v

  module Clients (rules : Rules) where
    open Rules rules

    -- These are external schemas over admissible inputs.  At any fixed
    -- x, each reduction uses operations only at x.
    Return : U → Set (a ⊔ b ⊔ c)
    Return x = ∀ P → Admit P → El (P x) → El (P pt)

    Move : ∀ A → ((z : U) → El (A z)) → ((z : U) → El (A z)) →
           U → Set (a ⊔ b ⊔ c)
    Move A f g x = ∀ Q → Test A Q → El (Q x (f x)) → El (Q x (g x))

    Agree : U → Set (a ⊔ b ⊔ c)
    Agree x = ∀ A → Admit A → ∀ f → Body A f → ∀ g → Body A g →
              f pt ≡ g pt → Move A f g x

    rebuild : ∀ A → Admit A → ((z : U) → El (A z)) → (z : U) → El (A z)
    rebuild A h f = E A h (f pt)

    To From : U → Set (a ⊔ b ⊔ c)
    To x = ∀ A h f → Body A f → Move A f (rebuild A h f) x
    From x = ∀ A h f → Body A f → Move A (rebuild A h f) f x

    mid : U → U
    mid = E Δ base pt

    In Out : U → Set (a ⊔ b ⊔ c)
    In x = ∀ P → Admit P → El (P x) → El (P (mid x))
    Out x = ∀ P → Admit P → El (P (mid x)) → El (P pt)

    -- Follow the first graph backwards, convert at their common
    -- endpoint and follow the second graph by the old Use rule.
    agree : ∀ {x} → Return x → Agree x
    agree {x} r A h f sf g sg e Q q m =
      E (λ z → Q z (g z)) (graph A h g sg Q q)
        (cast (λ t → El (Q pt t)) e
          (r (λ z → Q z (f z)) (graph A h f sf Q q) m)) x

    to : ∀ {x} → Agree x → To x
    to s A h f sf = s A h f sf (rebuild A h f) (section A h (f pt))
                      (rev (β A h (f pt)))

    from : ∀ {x} → Agree x → From x
    from s A h f sf = s A h (rebuild A h f) (section A h (f pt)) f sf
                        (β A h (f pt))

    -- Take only the identity in the first direction and only the
    -- constant point in the second.  Both rebuild to the same section.
    enter : ∀ {x} → To x → In x
    enter t P p = t Δ base id var (λ _ → P) (ignore P p)

    leave : ∀ {x} → From x → Out x
    leave t P p = t Δ base constant point (λ _ → P) (ignore P p)

    recover : ∀ {x} → In x → Out x → Return x
    recover i o P p m = o P p (i P p m)

    -- Optional computation laws.  Existence above requires no such
    -- law on a supplied return or either comparison.  The proof below
    -- follows the chosen equality, without uniqueness of its witnesses.
    Returnβ : Return pt → Set (a ⊔ b ⊔ c)
    Returnβ r = ∀ P p m → r P p m ≡ m

    Agreeβ : Agree pt → Set (a ⊔ b ⊔ c)
    Agreeβ s = ∀ A h f sf g sg e Q q m →
      s A h f sf g sg e Q q m ≡ cast (λ t → El (Q pt t)) e m

    Toβ : To pt → Set (a ⊔ b ⊔ c)
    Toβ t = ∀ A h f sf Q q m →
      t A h f sf Q q m ≡ cast (λ y → El (Q pt y)) (rev (β A h (f pt))) m

    Fromβ : From pt → Set (a ⊔ b ⊔ c)
    Fromβ t = ∀ A h f sf Q q m →
      t A h f sf Q q m ≡ cast (λ y → El (Q pt y)) (β A h (f pt)) m

    at-point : mid pt ≡ pt
    at-point = β Δ base pt

    Inβ : In pt → Set (a ⊔ b ⊔ c)
    Inβ i = ∀ P p m → i P p m ≡ cast (λ y → El (P y)) (rev at-point) m

    Outβ : Out pt → Set (a ⊔ b ⊔ c)
    Outβ o = ∀ P p m → o P p m ≡ cast (λ y → El (P y)) at-point m

    agree-β : ∀ r → Returnβ r → Agreeβ (agree r)
    agree-β r law A h f sf g sg e Q q m =
      β (λ z → Q z (g z)) (graph A h g sg Q q) _ ∙
      map (cast (λ t → El (Q pt t)) e)
          (law (λ z → Q z (f z)) (graph A h f sf Q q) m)

    to-β : ∀ s → Agreeβ s → Toβ (to s)
    to-β s law A h f sf = law A h f sf (rebuild A h f) (section A h (f pt))
                              (rev (β A h (f pt)))

    from-β : ∀ s → Agreeβ s → Fromβ (from s)
    from-β s law A h f sf = law A h (rebuild A h f) (section A h (f pt)) f sf
                                (β A h (f pt))

    enter-β : ∀ t → Toβ t → Inβ (enter t)
    enter-β t law P p = law Δ base id var (λ _ → P) (ignore P p)

    leave-β : ∀ t → Fromβ t → Outβ (leave t)
    leave-β t law P p = law Δ base constant point (λ _ → P) (ignore P p)

    recover-β : ∀ i o → Inβ i → Outβ o → Returnβ (recover i o)
    recover-β i o li lo P p m =
      lo P p (i P p m) ∙
      map (cast (λ y → El (P y)) at-point) (li P p m) ∙
      cancel (λ y → El (P y)) at-point m

  -- Substitution of earlier parameters by precomposition.  The rules,
  -- point comparison and argument at δ are those at σ δ.  An operation
  -- chosen in the new context need only agree *on each input* with the
  -- old one.  Each construction inherits this pointwise stability.
  -- This is not a claim that an arbitrary family of choices is stable.
  module Reindex {g d : Level} {Γ : Set g} {Θ : Set d} (σ : Θ → Γ)
                 (rules : Γ → Rules) (x : Γ → U) where
    module C = Clients

    agree-stable :
      (r : ∀ γ → C.Return (rules γ) (x γ))
      (s : ∀ δ → C.Return (rules (σ δ)) (x (σ δ))) →
      (∀ δ P p m → r (σ δ) P p m ≡ s δ P p m) →
      ∀ δ A h f sf g sg e Q q m →
        C.agree (rules (σ δ)) (r (σ δ)) A h f sf g sg e Q q m ≡
        C.agree (rules (σ δ)) (s δ) A h f sf g sg e Q q m
    agree-stable r s law δ A h f sf g sg e Q q m =
      map (λ v → E (λ z → Q z (g z)) (graph A h g sg Q q)
                  (cast (λ t → El (Q pt t)) e v) (x (σ δ)))
          (law δ (λ z → Q z (f z)) (graph A h f sf Q q) m)
      where open Rules (rules (σ δ))

    module Both
      (r : ∀ γ → C.Agree (rules γ) (x γ))
      (s : ∀ δ → C.Agree (rules (σ δ)) (x (σ δ)))
      (law : ∀ δ A h f sf g sg e Q q m →
             r (σ δ) A h f sf g sg e Q q m ≡ s δ A h f sf g sg e Q q m) where

      to-stable : ∀ δ A h f sf Q q m →
        C.to (rules (σ δ)) (r (σ δ)) A h f sf Q q m ≡
        C.to (rules (σ δ)) (s δ) A h f sf Q q m
      to-stable δ A h f sf =
        law δ A h f sf (E A h (f pt)) (section A h (f pt)) (rev (β A h (f pt)))
        where open Rules (rules (σ δ))

      from-stable : ∀ δ A h f sf Q q m →
        C.from (rules (σ δ)) (r (σ δ)) A h f sf Q q m ≡
        C.from (rules (σ δ)) (s δ) A h f sf Q q m
      from-stable δ A h f sf =
        law δ A h (E A h (f pt)) (section A h (f pt)) f sf (β A h (f pt))
        where open Rules (rules (σ δ))

    enter-stable :
      (t : ∀ γ → C.To (rules γ) (x γ))
      (t′ : ∀ δ → C.To (rules (σ δ)) (x (σ δ))) →
      (∀ δ A h f sf Q q m → t (σ δ) A h f sf Q q m ≡ t′ δ A h f sf Q q m) →
      ∀ δ P p m → C.enter (rules (σ δ)) (t (σ δ)) P p m ≡
                  C.enter (rules (σ δ)) (t′ δ) P p m
    enter-stable t t′ law δ P p = law δ Δ base id var (λ _ → P) (ignore P p)
      where open Rules (rules (σ δ))

    leave-stable :
      (t : ∀ γ → C.From (rules γ) (x γ))
      (t′ : ∀ δ → C.From (rules (σ δ)) (x (σ δ))) →
      (∀ δ A h f sf Q q m → t (σ δ) A h f sf Q q m ≡ t′ δ A h f sf Q q m) →
      ∀ δ P p m → C.leave (rules (σ δ)) (t (σ δ)) P p m ≡
                  C.leave (rules (σ δ)) (t′ δ) P p m
    leave-stable t t′ law δ P p = law δ Δ base constant point (λ _ → P) (ignore P p)
      where open Rules (rules (σ δ))

    recover-stable :
      (i : ∀ γ → C.In (rules γ) (x γ))
      (o : ∀ γ → C.Out (rules γ) (x γ))
      (i′ : ∀ δ → C.In (rules (σ δ)) (x (σ δ)))
      (o′ : ∀ δ → C.Out (rules (σ δ)) (x (σ δ))) →
      (∀ δ P p m → i (σ δ) P p m ≡ i′ δ P p m) →
      (∀ δ P p m → o (σ δ) P p m ≡ o′ δ P p m) →
      ∀ δ P p m → C.recover (rules (σ δ)) (i (σ δ)) (o (σ δ)) P p m ≡
                  C.recover (rules (σ δ)) (i′ δ) (o′ δ) P p m
    recover-stable i o i′ o′ li lo δ P p m =
      lo δ P p (i (σ δ) P p m) ∙ map (o′ δ P p) (li δ P p m)
