{-# OPTIONS --safe --without-K #-}

module Wall1.PublicAuthorization where

-- The two adjoints at the level of predicates ordered by implication.
-- This does not request a universe of codes for these predicates.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Agda.Builtin.Bool using (Bool; false; true)
open import LawV2.SelfContainmentGenerativity
  using (⊥; ¬_; _×_; _,_; sym; cong; trans; subst; Iso; iso; iso-to-inj)
open Iso
open import Wall1.Reconciliation using (module Pair; identity)
open import Wall1.OccludedReceipt using (module Service)
import Wall1.PrivateFrames as Relay

module Hide {W V : Set} (view : W → V) (permit : W → Set) where
  May Must : V → Set
  May v = Σ W (λ w → (view w ≡ v) × permit w)
  Must v = (w : W) → view w ≡ v → permit w

  module Test (public-rule : V → Set) where
    -- A complete list may include false positives.
    Complete = (w : W) → permit w → public-rule (view w)
    -- A sound authorization may omit private possibilities.
    Sound = (w : W) → public-rule (view w) → permit w

    least : Complete → (v : V) → May v → public-rule v
    least h v (w , p , ok) = subst public-rule p (h w ok)

    complete : ((v : V) → May v → public-rule v) → Complete
    complete h w ok = h (view w) (w , refl , ok)

    greatest : Sound → (v : V) → public-rule v → Must v
    greatest h v cert w p = h w (subst public-rule (sym p) cert)

    sound : ((v : V) → public-rule v → Must v) → Sound
    sound h w cert = h (view w) cert w refl

    exact : Complete → Sound → (v : V) → May v → Must v
    exact c s v m = greatest s v (least c v m)

  -- On reachable views the reverse implication always holds.
  reachable : (w : W) → Must (view w) → May (view w)
  reachable w all = w , refl , all w refl

  -- The information condition also suffices. Use the least complete
  -- public predicate. Constructing a local decision is a separate issue.
  sufficient : ((v : V) → May v → Must v) → Test.Complete May × Test.Sound May
  sufficient h = (λ w ok → w , refl , ok) , Test.sound May h

  constant : ((v : V) → May v → Must v) →
             (w t : W) → view w ≡ view t → permit w → permit t
  constant h w t p ok = h (view t) (w , p , ok) t refl

  close : ((w t : W) → view w ≡ view t → permit w → permit t) →
          (v : V) → May v → Must v
  close h v (w , p , ok) t q = h w t (trans p (sym q)) ok

-- Three scopes for a public promise over an entirely hidden pin.
-- A local service may vary with y. A public slot must be fixed before
-- y, but its implementation is allowed to vary. A bare map fixes all
-- inputs before y.
module Scope {X Y : Set} (x : X) (allow : Y → Iso X Y → Set) where
  open Pair X Y
  module P = Policy allow

  Local = (y : Y) → P.At.Op x y
  Slot = Σ Y (λ z → (y : Y) → Σ (P.At.Op x y) (λ m → to (fst m) x ≡ z))
  Map = Σ Link (λ f → (y : Y) → allow y f)

  forget-map : Map → Slot
  forget-map (f , ok) = to f x , λ y → (f , ok y) , refl

  forget-slot : Slot → Local
  forget-slot (z , use) y = fst (use y)

  module Natural (cov : P.Covariant) where
    -- One map that survives ALL pins suffices for the whole menu.
    full : Map → (v : Y) (g : Link) → allow v g
    full (f , ok) v g = subst (λ y → allow y g) (to-from b v)
      (cov b (from b v) f g (post-square f g) (ok (from b v)))
      where b = post f g

    -- One slot is sufficient just for the split.
    split : (s : Slot) (v : Y) → ¬ (fst s ≡ v) →
            (b : Iso Y Y) → to b v ≡ fst s → P.At.Split x (fst s)
    split (z , use) v ne =
      Service.At.combine x allow cov z (fst (use z)) (snd (use z)) v (fst (use v))
        (λ p → ne (trans (sym (snd (use v))) p))

-- Private frames implement a service everywhere, but there is no
-- fixed output even on the single marked input.
module LocalOnly (x : Bool) where
  open Scope x (Relay.Implements x)
  local-service : Local
  local-service = Relay.At.possible x

  no-slot : ¬ Slot
  no-slot (z , use) = different (trans (sym (at false)) (at true))
    where
    at : (y : Bool) → z ≡ y
    at y = trans (sym (snd (use y)))
      (Relay.sound {x} {y} {fst (fst (use y))} (snd (fst (use y))))
    different : ¬ (false ≡ true)
    different ()

-- Three positions. X has a second distinguished role C which cannot
-- be the preimage of the target mark. This violates homogeneity of
-- the other positions at fixed A, but respects every target recoding.
module SlotOnly where
  data Position : Set where A B C : Position
  open Pair Position Position

  allow : Position → Link → Set
  allow y f = ¬ (to f C ≡ y)

  open Scope A allow

  covariant : P.Covariant
  covariant b y f g sq ok p = ok (iso-to-inj b (trans (sq C) p))

  exchange : Position → Position
  exchange A = A
  exchange B = C
  exchange C = B

  swap : Link
  swap = iso exchange exchange twice twice
    where
    twice : ∀ u → exchange (exchange u) ≡ u
    twice A = refl
    twice B = refl
    twice C = refl

  ticket : Slot
  ticket = A , λ { A → (identity , (λ ())) , refl
                 ; B → (identity , (λ ())) , refl
                 ; C → (swap , (λ ())) , refl }

  no-map : ¬ Map
  no-map (f , ok) = ok (to f C) refl

  -- Concretely two comparisons at one and the same marked target.
  rename : Position → Position
  rename A = B
  rename B = A
  rename C = C

  changeAB : Link
  changeAB = iso rename rename twice twice
    where
    twice : ∀ u → rename (rename u) ≡ u
    twice A = refl
    twice B = refl
    twice C = refl

  witness : P.At.Split A A
  witness = Natural.split covariant ticket B (λ ()) changeAB refl
