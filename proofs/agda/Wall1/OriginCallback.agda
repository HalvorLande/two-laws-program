{-# OPTIONS --safe --without-K #-}

module Wall1.OriginCallback where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.SelfContainmentGenerativity
  using (⊥; ¬_; ⊤; tt; _×_; _,_; cong; trans; sym; Injective; Iso; iso)
open _×_ using (proj₂)
open Iso
open import Wall1.OriginHandoff using (module Witness; module Controls)

-- A receiver retains an evaluator. The only information from the
-- particular issuer that survives until the input arrives is its code.
-- All maps here are external. Object eligibility is a separate test.
record Delayed {I X Y : Set} (g : I → X → Y) (Code : Set) : Set where
  field
    send : I → Code
    run  : Code → X → Y
    law  : ∀ i x → run (send i) x ≡ g i x

  equal-code : ∀ {i j} → send i ≡ send j → ∀ x → g i x ≡ g j x
  equal-code {i} {j} p x = trans (sym (law i x))
    (trans (cong (λ c → run c x) p) (law j x))

  -- The same earlier code serves every later input in any context.
  later : {H : Set} (i : I) (x : H → X) → ∀ h → run (send i) (x h) ≡ g i (x h)
  later i x h = law i (x h)

-- With an installed return there is no choice to serialize.
fixed : {B A : Set} (r : B → A) → Delayed (λ (_ : ⊤) → r) ⊤
fixed r = record { send = λ _ → tt ; run = λ _ → r ; law = λ _ _ → refl }

-- The same conclusion holds for *all* faithful deliveries of an
-- injective forward map when only the delivered witness is observed.
module One {A B O : Set} (f : A → B) (obs : B → O)
           (mono : Injective f) (faithful : Injective obs) where
  open Witness f obs

  agree : (r s : Delivery) → ∀ b → back r b ≡ back s b
  agree r s b = mono (trans (right faithful r b) (sym (right faithful s b)))

  singleton : Delivery → Delayed back ⊤
  singleton r = record
    { send = λ _ → tt ; run = λ _ → back r ; law = agree r }

-- Deliberately vary the forward map. Each a chooses a reversible change
-- of coordinates taking a fixed point to a. The earlier index i chooses
-- such a change independently at each later b. No function type is
-- assumed to be an eligible stored object.
module Shifts {I B A : Set} (base : A) (shift : A → Iso A A)
              (hits : ∀ a → to (shift a) base ≡ a) (g : I → B → A) where
  forward : I → Iso (B × A) (B × A)
  to (forward i) (b , x) = b , from (shift (g i b)) x
  from (forward i) (b , x) = b , to (shift (g i b)) x
  to-from (forward i) (b , x) = cong (b ,_) (from-to (shift (g i b)) x)
  from-to (forward i) (b , x) = cong (b ,_) (to-from (shift (g i b)) x)

  returns : I → B × A → B × A
  returns i = from (forward i)

  -- Exact comparison at the SAME code carrier. Probing a single
  -- coordinate per b recovers the entire indexed response.
  recover : ∀ {C} → Delayed returns C → Delayed g C
  recover d = record
    { send = send
    ; run = λ c b → proj₂ (run c (b , base))
    ; law = λ i b → trans (cong proj₂ (law i (b , base))) (hits (g i b)) }
    where open Delayed d

  build : ∀ {C} → Delayed g C → Delayed returns C
  build d = record
    { send = send
    ; run = λ c → λ { (b , x) → b , to (shift (run c b)) x }
    ; law = λ i → λ { (b , x) →
        cong (λ a → b , to (shift a) x) (law i b) } }
    where open Delayed d

  -- Coverage is an extra obligation about the indexed computations.
  -- Under it, storing their inverses gives a code for every response.
  Covers : Set
  Covers = (h : B → A) → Σ I (λ i → ∀ b → g i b ≡ h b)

  module All {C : Set} (d : Delayed returns C) (cover : Covers) where
    open Delayed (recover d)

    curry : {H : Set} → (H → B → A) → H → C
    curry h z = send (fst (cover (h z)))

    beta : {H : Set} (h : H → B → A) → ∀ z b → run (curry h z) b ≡ h z b
    beta h z b = trans (law _ b) (snd (cover (h z)) b)

    natural : {H K : Set} (h : H → B → A) (s : K → H) →
              ∀ z → curry (λ w → h (s w)) z ≡ curry h (s z)
    natural h s z = refl

    -- Uniqueness additionally needs the codes to be separated by
    -- their readings. Extra hidden tags would violate this hypothesis.
    unique : (∀ c e → (∀ b → run c b ≡ run e b) → c ≡ e) →
             {H : Set} (h : H → B → A) (m : H → C) →
             (∀ z b → run (m z) b ≡ h z b) → ∀ z → m z ≡ curry h z
    unique sep h m ok z = sep _ _ (λ b → trans (ok z b) (sym (beta h z b)))

-- A concrete separation. With binary shifts and all binary responses,
-- even carrying a value of the input type cannot suffice as the code.
module Binary (B : Set) where
  swap : Bool → Iso Bool Bool
  swap false = iso (λ a → a) (λ a → a) (λ _ → refl) (λ _ → refl)
  swap true = iso Controls.flip Controls.flip Controls.twice Controls.twice

  hits : ∀ b → to (swap b) false ≡ b
  hits false = refl
  hits true = refl

  module S = Shifts false swap hits (λ (h : B → Bool) → h)

  apart : ∀ b → ¬ (b ≡ Controls.flip b)
  apart false ()
  apart true ()

  diagonal : ¬ Delayed S.returns B
  diagonal d = apart _ (law h (send h))
    where
    open Delayed (S.recover d)
    h : B → Bool
    h b = Controls.flip (run b b)
