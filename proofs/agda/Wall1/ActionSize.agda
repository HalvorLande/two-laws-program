{-# OPTIONS --safe --without-K #-}

module Wall1.ActionSize where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Unit using (⊤; tt)
open import LawV2.SelfContainmentGenerativity
  using (Injective; ¬_; ⊥-elim; sym; trans; cong; _×_; _,_)

-- Words have exactly n bits, least significant first. The empty word
-- selects the identity. No ordering or decidable equality on X is used.
Word : Nat → Set
Word zero = ⊤
Word (suc n) = Bool × Word n

module Orbit (X : Set) where
  End = X → X

  square : End → End
  square f x = f (f x)

  -- power k f is f raised to 2^k, so power 0 f = f.
  power : Nat → End → End
  power zero f = f
  power (suc k) f = power k (square f)

  run : (n : Nat) → End → Word n → End
  run zero f tt x = x
  run (suc n) f (false , w) x = run n (square f) w x
  run (suc n) f (true , w) x = f (run n (square f) w x)

  private
    Commute : End → End → Set
    Commute f g = ∀ x → f (g x) ≡ g (f x)

    left : ∀ f g → Commute f g → Commute (square f) g
    left f g p x = trans (cong f (p x)) (p (f x))

    right : ∀ f g → Commute f g → Commute f (square g)
    right f g p x = trans (p (g x)) (cong g (p x))

    words : ∀ n f g → Commute f g → (w : Word n) → Commute f (run n g w)
    words zero f g p tt x = refl
    words (suc n) f g p (false , w) x = words n f (square g) (right f g p) w x
    words (suc n) f g p (true , w) x = trans (p (run n (square g) w x))
      (cong g (words n f (square g) (right f g p) w x))

    -- Commuting maps agreeing at a single point agree there after
    -- repeated squaring. No equality of functions is needed.
    agree : ∀ k f g → Commute f g → ∀ x → f x ≡ g x → power k f x ≡ power k g x
    agree zero f g p x e = e
    agree (suc k) f g p x e = agree k (square f) (square g)
      (right (square f) g (left f g p)) x
      (trans (cong f e) (trans (p x) (cong g e)))

    power-cong : ∀ k f g → (∀ x → f x ≡ g x) → ∀ x → power k f x ≡ power k g x
    power-cong zero f g e = e
    power-cong (suc k) f g e = power-cong k (square f) (square g)
      (λ x → trans (e (f x)) (cong g (e x)))

    square-run : ∀ n f (w : Word n) x → square (run n f w) x ≡ run n (square f) w x
    square-run zero f tt x = refl
    square-run (suc n) f (false , w) x = square-run n (square f) w x
    square-run (suc n) f (true , w) x = cong f
      (trans (sym (words n f (square f) (λ _ → refl) w (run n (square f) w x)))
             (cong f (square-run n (square f) w x)))

    power-run : ∀ k n f (w : Word n) x → power k (run n f w) x ≡ run n (power k f) w x
    power-run zero n f w x = refl
    power-run (suc k) n f w x =
      trans (power-cong k _ _ (square-run n f w) x) (power-run k n (square f) w x)

    twice : ∀ k f x → square (power k f) x ≡ power (suc k) f x
    twice zero f x = refl
    twice (suc k) f x = twice k (square f) x

    fixed : ∀ n f (w : Word n) x → f x ≡ x → run n f w x ≡ x
    fixed zero f tt x e = refl
    fixed (suc n) f (false , w) x e = fixed n (square f) w x (trans (cong f e) e)
    fixed (suc n) f (true , w) x e =
      trans (cong f (fixed n (square f) w x (trans (cong f e) e))) e

    lift : ∀ n f {x y} → f x ≡ f y → power n f x ≡ power n f y
    lift zero f e = e
    lift (suc n) f e = lift n (square f) (cong f e)

  -- At x, the full period returns and the half period moves. Even and
  -- odd words cannot collide. Raise their commuting actions to the half
  -- period and compare their values at this same x.
  module Step (k : Nat) (f : End) (x : X)
              (period : power (suc k) f x ≡ x)
              (moves : ¬ (power k f x ≡ x)) where
    even odd : Word k → End
    even w = run (suc k) f (false , w)
    odd w = run (suc k) f (true , w)

    private
      fold : ∀ w → run k (square (power k f)) w x ≡ x
      fold w = fixed k (square (power k f)) w x (trans (twice k f x) period)

      even-power : ∀ w → power k (even w) x ≡ x
      even-power w = trans (power-run k (suc k) f (false , w) x) (fold w)

      odd-power : ∀ w → power k (odd w) x ≡ power k f x
      odd-power w = trans (power-run k (suc k) f (true , w) x) (cong (power k f) (fold w))

      -- Every even word returns at the full period too. Thus f is
      -- cancellable here without assuming a global permutation.
      returns : ∀ w → power (suc k) f (even w x) ≡ even w x
      returns w = trans (commute-power k (square f) (even w)
        (words k (square f) (square f) (λ _ → refl) w) x) (cong (even w) period)
        where
        commute-power : ∀ n g h → Commute g h → Commute (power n g) h
        commute-power zero g h p = p
        commute-power (suc n) g h p = commute-power n (square g) h (left g h p)

    separate : ∀ u v → ¬ (odd u x ≡ even v x)
    separate u v e = moves (trans (sym (odd-power u))
      (trans (agree k (odd u) (even v)
         (words (suc k) (odd u) f (λ y → sym (words (suc k) f f (λ _ → refl) (true , u) y))
                (false , v)) x e) (even-power v)))

    extend : Injective (λ w → even w x) → Injective (λ w → run (suc k) f w x)
    extend smaller {false , u} {false , v} e = cong (λ w → false , w) (smaller e)
    extend smaller {false , u} {true , v} e = ⊥-elim (separate v u (sym e))
    extend smaller {true , u} {false , v} e = ⊥-elim (separate u v e)
    extend smaller {true , u} {true , v} e = cong (λ w → true , w)
      (smaller (trans (sym (returns u))
        (trans (lift (suc k) f {even u x} {even v x} e) (returns v))))

  -- For an action of C_(2^(k+1)), distinguishing its half-turn from
  -- identity at one state therefore needs at least 2^(k+1) states.
  lower : ∀ k f x → power (suc k) f x ≡ x → ¬ (power k f x ≡ x) →
          Injective (λ w → run (suc k) f w x)
  lower zero f x period moves = Step.extend zero f x period moves (λ { {tt} {tt} e → refl })
  lower (suc k) f x period moves = Step.extend (suc k) f x period moves
    (lower k (square f) x period moves)
