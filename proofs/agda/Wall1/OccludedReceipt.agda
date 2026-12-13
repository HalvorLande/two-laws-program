{-# OPTIONS --safe --without-K #-}

module Wall1.OccludedReceipt where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Agda.Builtin.Bool using (Bool; false; true)
open import LawV2.SelfContainmentGenerativity
  using (⊥; ¬_; _×_; _,_; cong; trans; sym; subst; Iso; iso-to-inj; Injective)
open Iso
open import Wall1.Reconciliation using (module Pair; _then_)
import Wall1.IndependentFork as Fork
import Wall1.PrivateFrames as Relay
import Wall1.TwoPins as Two

-- A token in a public view. Only its action on ONE specific input
-- must be settled in advance. The actual comparison may vary with
-- the hidden state, as may every other part of its implementation.
module Service {X Y : Set} (x : X) (allow : Y → Iso X Y → Set)
               (cov : Pair.Policy.Covariant X Y allow) where
  open Pair X Y
  module P = Policy allow

  module At (y : Y) where
    module A = P.At x y

    -- Bring an authorized miss at v back to the marked endpoint y.
    -- The recoding acts on both the point and the matching.
    combine : (m : A.Op) → A.Yes m → (v : Y) (n : P.At.Op x v) →
              ¬ (P.At.Yes x v n) →
              (b : Iso Y Y) → to b v ≡ y → A.Split
    combine m hit v (g , ok) miss b refl =
      A.split m ((g then b) , cov b v g (g then b) (λ _ → refl) ok)
              hit (λ p → miss (iso-to-inj b p))

    -- An even weaker test suffices. The two authorized deliveries
    -- agree under one FIXED public reading. The first hits, and the
    -- reading separates the second pin from the first pin.
    probe : {O : Set} (read : Y → O) (v : Y) →
            ¬ (read y ≡ read v) → (m : A.Op) → A.Yes m →
            (n : P.At.Op x v) → read (to (fst m) x) ≡ read (to (fst n) x) →
            (b : Iso Y Y) → to b v ≡ y → A.Split
    probe read v ne m hit n same = combine m hit v n
      (λ eq → ne (trans (sym (cong read hit)) (trans same (cong read eq))))

  -- The statement is indexed by one public request. Registration
  -- need not be complete, and rejections need never be observable.
  record Receipt (V : Set) (view : Y → V) : Set₁ where
    field
      issued : V → Set
      slot : V → Y
      honor : (y : Y) → issued (view y) → P.At.Op x y
      delivers : (y : Y) (u : issued (view y)) → to (fst (honor y u)) x ≡ slot (view y)

    -- If the announced slot is itself one possible pin and another
    -- indistinguishable pin can be recoded to it, the split follows.
    force : (y v : Y) → (u : issued (view y)) → slot (view y) ≡ y →
            view y ≡ view v → ¬ (y ≡ v) → (b : Iso Y Y) → to b v ≡ y →
            P.At.Split x y
    force y v u calibrated same ne =
      At.combine y (honor y u) hit v (honor v w)
        (λ p → ne (trans (sym calibrated)
          (trans (cong slot same) (trans (sym (delivers v w)) p))))
      where
      w = subst issued same u
      hit = trans (delivers y u) calibrated

    -- If the receiver can freely choose any pin without changing the
    -- visible view, calibration needs no independently assumed hit.
    hidden-pin : (s : Y) → (u : issued (view s)) →
             ((v : Y) → view s ≡ view v) →
             (v : Y) → ¬ (slot (view s) ≡ v) →
             (b : Iso Y Y) → to b v ≡ slot (view s) →
             P.At.Split x (slot (view s))
    hidden-pin s u hidden v ne = force y v (subst issued (hidden y) u)
      (sym (cong slot (hidden y))) (trans (sym (hidden y)) (hidden v)) ne
      where y = slot (view s)

  -- Transport the two operations to an arbitrary presentation of
  -- the target pin, keeping the source and the observer fixed.
  move : (u : Y) → P.At.Split x u → (v : Y) → (b : Iso Y Y) →
         to b u ≡ v → P.At.Split x v
  move u w .(to b u) b refl =
    P.At.split
      ((f then b) , cov b u f (f then b) (λ _ → refl) (snd meet))
      ((g then b) , cov b u g (g then b) (λ _ → refl) (snd apart))
      (cong (to b) hits) (λ p → misses (iso-to-inj b p))
    where
    open P.At.Split w
    f = fst meet
    g = fst apart

-- An address is genuine structure. A deterministic equivariant
-- announcement cannot invent it on a symmetric input.
no-address : {V Y : Set} (name : V → Y) (act : V → V) (b : Iso Y Y) →
             ((v : V) → name (act v) ≡ to b (name v)) →
             (u : V) → act u ≡ u → ¬ (to b (name u) ≡ name u) → ⊥
no-address name act b law u fixed ne = ne (trans (sym (law u)) (cong name fixed))

module Forked (x : Bool) where
  open Fork
  open Pair Bool Bool

  -- The sender's inherited view at either completed history.
  local-view : Bool → Cell
  local-view y = cell (prepared x y) L

  invisible : (u v : Bool) → local-view u ≡ local-view v
  invisible u v = refl

  module Apply (allow : Bool → Link → Set) (cov : Policy.Covariant allow) where
    module S = Service x allow cov
    module P = Policy allow

    at-every-pin : (r : S.Receipt Cell local-view) → S.Receipt.issued r (local-view x) →
                   (y : Bool) → P.At.Split x y
    at-every-pin r u y = S.move z w y (fst h) (snd h)
      where
      open S.Receipt r
      z = slot (local-view x)
      h = Two.reach z y
      w = hidden-pin x u (invisible x) (Two.flip z) (λ p → Two.moved z (sym p))
                 Two.swap (Relay.twice false z)

    after-both-orders : (r : S.Receipt Cell local-view) → S.Receipt.issued r (local-view x) →
       (y : Bool) → ¬ (left-first x y ≡ right-first x y) × P.At.Split x y
    after-both-orders r u y = different-orders x y , at-every-pin r u y

  module Counter = Apply (Relay.Implements x) (Relay.At.covariant x)

  relay-no-receipt : (r : Counter.S.Receipt Cell local-view) →
                     ¬ Counter.S.Receipt.issued r (local-view x)
  relay-no-receipt r u = Relay.At.no-split x x (Counter.at-every-pin r u x)

  cannot-name : (name : Cell → Bool) →
    ((c : Cell) → name c ≡ Two.flip (name c)) → ⊥
  cannot-name name h = no-address name (λ c → c) Two.swap h (locked x) refl
                         (Two.moved (name (locked x)))
