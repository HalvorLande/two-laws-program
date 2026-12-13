{-# OPTIONS --safe --without-K #-}

module SchemaAmalgamation where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Unit using (tt)
open import Schema2

-- This proof refers to the archived E-1 substitution constructors.
-- Sub Γ Δ presents a function from the carrier of Δ to that of Γ.
-- No constructor for an arbitrary function between carriers is assumed.

private
  map-eq : {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
  map-eq f refl = refl

  chain : {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
  chain refl e = e

  back : ∀ {ℓ} {A : Set ℓ} {x y : A} → x ≡ y → y ≡ x
  back refl = refl

-- Realize any legal base substitution equipped with a value of a new
-- entry over it. Each of the five cases uses its own typed image rule.
module Entry {Γ Δ : SchemaContext} (k : EntryKind)
             (p : ContextPayload (raw Γ) k) (σ : Sub Γ Δ) where
  Section = (δ : Carrier Δ) → payload-family p (apply σ δ)

  image : Section → Sub (extend Γ k p) Δ
  image = add k p
    where
    add : (j : EntryKind) (q : ContextPayload (raw Γ) j) →
          ((δ : Carrier Δ) → payload-family q (apply σ δ)) →
          Sub (extend Γ j q) Δ
    add universe/type-parameter _ = type-image-sub σ
    add opaque-element q = term-image-sub {A = q} σ
    add library-reference q = library-image-sub {A = q} σ
    add interval-variable _ = dimension-image-sub σ
    add cofibration-assumption q = cofibration-image-sub {φ = q} σ

image-β : {Γ Δ : SchemaContext} (k : EntryKind)
          (p : ContextPayload (raw Γ) k) (σ : Sub Γ Δ)
          (t : Entry.Section k p σ) (δ : Carrier Δ) →
          apply (Entry.image k p σ t) δ ≡ (apply σ δ , t δ)
image-β universe/type-parameter _ _ _ _ = refl
image-β opaque-element _ _ _ _ = refl
image-β library-reference _ _ _ _ = refl
image-β interval-variable _ _ _ _ = refl
image-β cofibration-assumption _ _ _ _ = refl

-- A weakened payload over a pair uses the original base alone.
weaken-fiber : {Γ : SchemaContext} {l : EntryKind}
               (a : ContextPayload (raw Γ) l) (r : EntryKind)
               (b : ContextPayload (raw Γ) r) (u : Carrier (extend Γ l a)) →
               payload-family (weaken-payload {outer-payload = a} b) u ≡
               payload-family b (fst u)
weaken-fiber _ universe/type-parameter _ _ = refl
weaken-fiber _ opaque-element _ _ = refl
weaken-fiber _ library-reference _ _ = refl
weaken-fiber _ interval-variable _ _ = refl
weaken-fiber _ cofibration-assumption _ _ = refl

private
  cast : {X Y : Set} → X ≡ Y → X → Y
  cast refl x = x

  invert : {X Y : Set} (p : X ≡ Y) (x : X) → cast (back p) (cast p x) ≡ x
  invert refl _ = refl

  recover : {X Y : Set} (p : X ≡ Y) (y : Y) → cast p (cast (back p) y) ≡ y
  recover refl _ = refl

module Independent (Γ : SchemaContext) (l r : EntryKind)
                   (a : ContextPayload (raw Γ) l) (b : ContextPayload (raw Γ) r) where
  L = extend Γ l a
  R = extend Γ r b
  b′ = weaken-payload {outer-payload = a} b
  J = extend L r b′
  K = extend R l (weaken-payload {outer-payload = b} a)

  same : (u : Carrier L) → payload-family b′ u ≡ payload-family b (fst u)
  same = weaken-fiber {Γ} a r b

  -- The equality on the common base is part of the cone. In particular
  -- uniqueness below requires no proof-irrelevance principle.
  Cone = Σ (Carrier L) (λ u → Σ (Carrier R) (λ v → fst u ≡ fst v))

  restore : (u : Carrier L) (v : Carrier R) → fst u ≡ fst v → payload-family b′ u
  restore (γ , x) (.γ , y) refl = cast (back (same (γ , x))) y

  join : Cone → Carrier J
  join (u , (v , e)) = u , restore u v e

  expose : Carrier J → Cone
  expose (u , t) = u , ((fst u , cast (same u) t) , refl)

  keep : (c : Cone) → expose (join c) ≡ c
  keep ((γ , x) , ((.γ , y) , refl)) =
    map-eq (λ t → (γ , x) , ((γ , t) , refl)) (recover (same (γ , x)) y)

  rebuild : (w : Carrier J) → join (expose w) ≡ w
  rebuild (u , t) = map-eq (λ y → u , y) (invert (same u) t)

  -- Both projections are legal substitutions.
  left : Sub L J
  left = weaken

  right : Sub R J
  right = Entry.image r b (weaken ∘s left) (λ w → cast (same (fst w)) (snd w))

  right-β : (w : Carrier J) → apply right w ≡ fst (snd (expose w))
  right-β w = image-β r b (weaken ∘s left) (λ z → cast (same (fst z)) (snd z)) w

  module Lift {Δ : SchemaContext} (s : Sub L Δ) (t : Sub R Δ)
              (agree : (δ : Carrier Δ) → fst (apply s δ) ≡ fst (apply t δ)) where
    cone : Carrier Δ → Cone
    cone δ = apply s δ , (apply t δ , agree δ)

    -- Construct a legal mediator by extending s with the second value.
    mediate : Sub J Δ
    mediate = Entry.image r b′ s (λ δ → snd (join (cone δ)))

    realizes : (δ : Carrier Δ) → apply mediate δ ≡ join (cone δ)
    realizes δ = image-β r b′ s (λ d → snd (join (cone d))) δ

    both : (δ : Carrier Δ) → expose (apply mediate δ) ≡ cone δ
    both δ = chain (map-eq expose (realizes δ)) (keep (cone δ))

    first : (δ : Carrier Δ) → apply (left ∘s mediate) δ ≡ apply s δ
    first δ = map-eq fst (both δ)

    second : (δ : Carrier Δ) → apply (right ∘s mediate) δ ≡ apply t δ
    second δ = chain (right-β (apply mediate δ)) (map-eq (λ z → fst (snd z)) (both δ))

    unique : (m : Sub J Δ) → ((δ : Carrier Δ) → expose (apply m δ) ≡ cone δ) →
             (δ : Carrier Δ) → apply m δ ≡ apply mediate δ
    unique m h δ = chain (back (rebuild (apply m δ)))
      (chain (map-eq join (h δ)) (back (realizes δ)))

    -- Exchange is the actual archived rule for independent entries.
    reversed : Sub K Δ
    reversed = exchange {Γ} {r} {l} {b} {a} ∘s mediate

    roundtrip : (δ : Carrier Δ) →
               apply (exchange {Γ} {l} {r} {a} {b} ∘s reversed) δ ≡ apply mediate δ
    roundtrip δ = exchange-inverse {Γ} {r} {l} {b} {a} (apply mediate δ)

  -- A further private test substitution can happen before or after the
  -- lift. The agreement witness is reindexed along the same map.
  module Reindex {Δ Θ : SchemaContext} (s : Sub L Δ) (t : Sub R Δ)
                 (agree : (δ : Carrier Δ) → fst (apply s δ) ≡ fst (apply t δ))
                 (ρ : Sub Δ Θ) where
    module Old = Lift s t agree
    module New = Lift (s ∘s ρ) (t ∘s ρ) (λ θ → agree (apply ρ θ))

    natural : (θ : Carrier Θ) → apply (Old.mediate ∘s ρ) θ ≡ apply New.mediate θ
    natural = New.unique (Old.mediate ∘s ρ) (λ θ → Old.both (apply ρ θ))

-- Concrete semantic control in the archived E-1 model. A private bit
-- and a constant true face can be instantiated together in either order.
-- Making the face inspect the new bit rules out the false instance.
module Control where
  module D = Independent empty interval-variable cofibration-assumption tt (λ _ → true)

  choose : Bool → Sub (interval empty) empty
  choose y = dimension-image-sub id-sub (λ _ → y)

  promise : Sub D.R empty
  promise = cofibration-image-sub id-sub (λ _ → holds-true)

  module Free (y : Bool) where
    module M = D.Lift (choose y) promise (λ _ → refl)

    both-orders : apply (exchange {empty} {interval-variable} {cofibration-assumption}
                           {tt} {λ _ → true} ∘s M.reversed) tt ≡ apply M.mediate tt
    both-orders = M.roundtrip tt

    retains-bit : snd (apply (D.left ∘s M.mediate) tt) ≡ y
    retains-bit = map-eq snd (M.first tt)

  guarded = cofibration (interval empty) (top-interval {empty})

  allowed : Sub guarded empty
  allowed = cofibration-image-sub {φ = top-interval {empty}} (choose true) (λ _ → holds-true)

  data Empty : Set where

  impossible : (m : Sub guarded empty) → snd (fst (apply m tt)) ≡ false → Empty
  impossible m e = bad (snd (apply m tt)) e
    where
    bad : {b : Bool} → Holds b → b ≡ false → Empty
    bad holds-true ()
