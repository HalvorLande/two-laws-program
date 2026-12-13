{-# OPTIONS --safe --without-K #-}

module Wall1.RoutesExchange where

-- No identity type or comparison between proofs is read by the
-- consumer. We require a decidable test on evidence, which is an
-- extra ability. A record means a list of four contextual inputs.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Unit using (⊤; tt)
open import LawV2.SelfContainmentGenerativity using (⊥; sym; trans; cong; Iso; iso)
open import Wall1.ImageUnit using (Dec; yes; no; Equality)

private
  variable F G H K : Set
  void : {A : Set} → ⊥ → A
  void ()

record Inputs (F G : Set) : Set where
  constructor slots
  field
    start : F
    check mark₁ mark₂ : G

-- Exchange the two spare values precisely when the proposed result
-- does not match the client's reading at this input.
module Gate {F G : Set} (p : F → G) (test : Equality G) where
  run : Inputs F G → Inputs F G
  run (slots x y u v) with test y (p x)
  ... | yes _ = slots x y u v
  ... | no _ = slots x y v u

  accept : ∀ x y u v → y ≡ p x → run (slots x y u v) ≡ slots x y u v
  accept x y u v h with test y (p x)
  ... | yes _ = refl
  ... | no k = void (k h)

  reject : ∀ x y u v → (y ≡ p x → ⊥) → run (slots x y u v) ≡ slots x y v u
  reject x y u v h with test y (p x)
  ... | yes k = void (h k)
  ... | no _ = refl

  twice : ∀ t → run (run t) ≡ t
  twice (slots x y u v) with test y (p x)
  ... | yes e = accept x y u v e
  ... | no e = reject x y v u e

  reversible : Iso (Inputs F G) (Inputs F G)
  reversible = iso run run twice twice

-- On the founding square, left = outer action at a, right = outer
-- action at b, top = inner action under w, bottom = inner action at D.
module Square {F G H K : Set} (left : F → G) (right : H → K)
              (top : F → H) (bottom : G → K) where
  first second : F → K
  first x = bottom (left x)
  second x = right (top x)
  Commutes = ∀ x → first x ≡ second x

  -- Compatibility with weakening to each of the four slots determines
  -- the action on these simultaneous assignments.
  move : Inputs F G → Inputs H K
  move (slots x y u v) = slots (top x) (bottom y) (bottom u) (bottom v)

  module Test (eqG : Equality G) (eqK : Equality K) where
    module L = Gate left eqG
    module R = Gate right eqK
    Invariant = ∀ t → move (L.run t) ≡ R.run (move t)

    -- A single mismatched endpoint forces every pair of spare values
    -- to coalesce. No inverse of either outer map is needed.
    collapse : Invariant → (x : F) → (first x ≡ second x → ⊥) →
               ∀ u v → bottom u ≡ bottom v
    collapse n x fail u v = cong Inputs.mark₁
      (trans (sym (cong move (L.accept x (left x) u v refl)))
        (trans (n (slots x (left x) u v))
               (R.reject (top x) (first x) (bottom u) (bottom v) fail)))

    distinct : Invariant → (u v : G) → (bottom u ≡ bottom v → ⊥) → Commutes
    distinct n u v apart x with eqK (first x) (second x)
    ... | yes h = h
    ... | no bad = void (apart (collapse n x bad u v))

    -- With a section for bottom, choose the marks from the actual
    -- disputed answers. This also works for empty and singleton fibers.
    onto : Invariant → (back : K → G) → (∀ z → bottom (back z) ≡ z) → Commutes
    onto n back sec x with eqK (first x) (second x)
    ... | yes h = h
    ... | no bad = trans (collapse n x bad (left x) (back (second x))) (sec (second x))

    faithful : (∀ u v → bottom u ≡ bottom v → u ≡ v) → Commutes → Invariant
    faithful inj h (slots x y u v) with eqG y (left x)
    ... | yes p = sym (R.accept _ _ _ _ (trans (cong bottom p) (h x)))
    ... | no k = sym (R.reject _ _ _ _ (λ eq → k (inj y (left x) (trans eq (sym (h x))))))

    -- If bottom loses every distinction the exchange is invisible,
    -- even when the two routes disagree.
    blind : (∀ u v → bottom u ≡ bottom v) → Invariant
    blind same (slots x y u v) with eqG y (left x) | eqK (bottom y) (second x)
    ... | yes _ | yes _ = refl
    ... | no _ | no _ = refl
    ... | yes _ | no _ rewrite same u v = refl
    ... | no _ | yes _ rewrite same u v = refl

module Loss where
  module S = Square (λ (_ : ⊤) → false) (λ (_ : ⊤) → true) (λ x → x) (λ _ → false)
  dec : Equality Bool
  dec false false = yes refl
  dec false true = no (λ ())
  dec true false = no (λ ())
  dec true true = yes refl

  module T = S.Test dec dec
  hidden : T.Invariant
  hidden = T.blind (λ _ _ → refl)

  fails : S.Commutes → ⊥
  fails h with h tt
  ... | ()
