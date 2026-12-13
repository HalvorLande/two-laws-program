{-# OPTIONS --safe --cubical --guardedness #-}

module RecordGeometry.PublicReplay where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (Bool; false; true; false≢true)
open import Cubical.Data.Empty.Base using (⊥)
open import Cubical.Data.Sigma.Base using (_×_)

-- Public commands are total and deterministic. Refusal, timing or a fault
-- must be included in the interface if a test can observe them.
data Test (Command Reply Result : Type₀) : Type₀ where
  stop : Result → Test Command Reply Result
  ask  : Command → (Reply → Test Command Reply Result) → Test Command Reply Result

module Public (State Command Reply : Type₀)
              (reply : State → Command → Reply)
              (next : State → Command → State) where

  run : {A : Type₀} → State → Test Command Reply A → A
  run x (stop a) = a
  run x (ask c k) = run (next x c) (k (reply x c))

  -- The test chooses its continuation from each reply and may return
  -- any result, including a transcript. Every run terminates.
  module Related (R : State → State → Type₀)
                 (match : ∀ {x y} → R x y → ∀ c → reply x c ≡ reply y c)
                 (closed : ∀ {x y} → R x y → ∀ c → R (next x c) (next y c)) where
    preserve : ∀ {A x y} → R x y → (t : Test Command Reply A) → run x t ≡ run y t
    preserve r (stop a) = refl
    preserve {x = x} {y} r (ask c k) =
      preserve (closed r c) (k (reply x c)) ∙ cong (λ b → run (next y c) (k b)) (match r c)

  -- Conversely, even tests returning a single reply suffice to define
  -- a relation with both properties. Prefix a suffix test by one command.
  Same : State → State → Type₀
  Same x y = (t : Test Command Reply Reply) → run x t ≡ run y t

  first : ∀ {x y} → Same x y → ∀ c → reply x c ≡ reply y c
  first p c = p (ask c stop)

  suffix : ∀ {x y} → Same x y → ∀ c → Same (next x c) (next y c)
  suffix p c t = p (ask c (λ _ → t))

  all-results : ∀ {A x y} → Same x y → (t : Test Command Reply A) → run x t ≡ run y t
  all-results = Related.preserve Same first suffix

module Control where
  -- A live value and a hidden bit recording whether a backup is maintained.
  State = Bool × Bool
  data Online : Type₀ where
    read replay : Online
    write : Bool → Online

  answer : State → Online → Bool
  answer x _ = fst x

  update : State → Online → State
  update x read = x
  update x replay = x
  update x (write b) = b , snd x

  Agree : State → State → Type₀
  Agree x y = fst x ≡ fst y

  stable : ∀ {x y} → Agree x y → ∀ c → Agree (update x c) (update y c)
  stable p read = p
  stable p replay = p
  stable p (write b) = refl

  module Live = Public State Online Bool answer update
  module Hidden = Live.Related Agree (λ p _ → p) stable

  invisible : ∀ {A} (b : Bool) (t : Test Online Bool A) →
              Live.run (b , false) t ≡ Live.run (b , true) t
  invisible b t = Hidden.preserve refl t

  -- Extend the command set while preserving every online transition.
  data Extended : Type₀ where
    live : Online → Extended
    audit : Extended

  observe : State → Extended → Bool
  observe x (live c) = answer x c
  observe x audit = snd x

  advance : State → Extended → State
  advance x (live c) = update x c
  advance x audit = x

  module Audited = Public State Extended Bool observe advance

  visible : ∀ b → Audited.Same (b , false) (b , true) → ⊥
  visible b p = false≢true (p (ask audit stop))
