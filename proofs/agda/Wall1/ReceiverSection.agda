{-# OPTIONS --safe --without-K #-}

module Wall1.ReceiverSection where

open import Agda.Builtin.Equality using (_≡_; refl)
open import LawV2.SelfContainmentGenerativity using (¬_; sym; trans; cong; subst; inr)
open import Agda.Builtin.Sigma using (_,_)
open import Wall1.FirstStep using (Response)
open Response
import Wall1.ReceiverSupport as S

-- A result about the reader alone. The owner may have arbitrary
-- points, with no elimination rule or computation proof. Naturality
-- along constant-in-the-argument maps already gives uniqueness.
module Reader (U : Set) (u : U) where
  Read : Set₁
  Read = (P : U → Set) → ((z : U) → P z) → P u

  Natural : Read → Set₁
  Natural d = (P Q : U → Set) (h : ∀ z → P z → Q z) (f : ∀ z → P z) →
              d Q (λ z → h z (f z)) ≡ h u (d P f)

  eval : Read
  eval P f = f u

  lawful : Natural eval
  lawful P Q h f = refl

  -- Use the owner itself as the constant test family. No new type
  -- former or small code for all families is required.
  unique : (d : Read) → Natural d → ∀ P f → d P f ≡ eval P f
  unique d respects P f = respects (λ _ → U) P (λ z _ → f z) (λ _ → u)

  -- With only constant families, the chosen point is free.
  module Constant (d : (A : Set) → (U → A) → A)
                  (law : (A B : Set) (h : A → B) (f : U → A) →
                         d B (λ z → h (f z)) ≡ h (d A f)) where
    point = d U (λ z → z)
    represented : ∀ A f → d A f ≡ f point
    represented A f = law U A f (λ z → z)

-- Small dependent families in the external response model. No function
-- extensionality, uniqueness of proofs, judgmental eta or internal code
-- for the space of all families is assumed.
module Owner {U : Set} {u : U} (response : Response U u) where
  Section : (U → Set) → Set
  Section P = (z : U) → P z

  module Read (P : U → Set) where
    send : P u → Section P
    send = use response P

    eval : Section P → P u
    eval f = f u

    beta : ∀ b → eval (send b) ≡ b
    beta = compute response P

    -- Apply the full operation to an equality family. This argument
    -- needs more than just the displayed computation at one fixed P.
    agree : (f g : Section P) → eval f ≡ eval g → ∀ z → f z ≡ g z
    agree f g = use response (λ z → f z ≡ g z)

    eta : (f : Section P) → ∀ z → send (eval f) z ≡ f z
    eta f = agree (send (eval f)) f (beta (eval f))

    -- A decoder that respects pointwise equality cannot make any
    -- different choice, even on a section with no supplied origin.
    unique : (d : Section P → P u) →
             (∀ f g → (∀ z → f z ≡ g z) → d f ≡ d g) →
             (∀ b → d (send b) ≡ b) → ∀ f → d f ≡ eval f
    unique d respects correct f =
      trans (sym (respects (send (eval f)) f (eta f))) (correct (eval f))

    module Client (Q : P u → Set) (ask : (b : P u) → Q b) where
      run : (f : Section P) → Q (eval f)
      run f = ask (eval f)

      replay : ∀ b → subst Q (beta b) (run (send b)) ≡ ask b
      replay b = natural (beta b)
        where
        natural : ∀ {s t} (e : s ≡ t) → subst Q e (ask s) ≡ ask t
        natural refl = refl

    -- Any pointwise-respecting reorganizing of the delivered section
    -- recovers the old answer exactly when it recovers all sections
    -- pointwise. Neither side includes the authority proving beta.
    module Code {C : Set} (pack : Section P → C)
                (respects : ∀ f g → (∀ z → f z ≡ g z) → pack f ≡ pack g) where
      restore : (d : C → P u) → (∀ b → d (pack (send b)) ≡ b) →
                (f : Section P) → ∀ z → send (d (pack f)) z ≡ f z
      restore d ok f = agree _ f (trans (beta (d (pack f)))
        (unique (λ g → d (pack g)) (λ g h e → cong d (respects g h e)) ok f))

      extract : (unpack : C → Section P) → (∀ f z → unpack (pack f) z ≡ f z) →
                ∀ b → eval (unpack (pack (send b))) ≡ b
      extract unpack ok b = trans (ok (send b) u) (beta b)

  -- Every map of families commutes with delivery pointwise. The
  -- operation itself and its computation suffice for this conclusion.
  natural : (P Q : U → Set) (h : ∀ z → P z → Q z) (b : P u) → ∀ z →
    h z (use response P b z) ≡ use response Q (h u b) z
  natural P Q h b = Read.agree Q (λ z → h z (use response P b z))
    (use response Q (h u b))
    (trans (cong (h u) (compute response P b)) (sym (compute response Q (h u b))))

  -- Existing constant-motive instance in the alternative of
  -- ReceiverSupport. The extra type varies functorially with A.
  -- It is sufficient to keep the section, even with no raw seed.
  module Hidden where
    open S.Duplicate
    open C

    H : Set → Set
    H A = U → A

    store : (A : Set) → (I → A) → H A
    store A w = use response (λ _ → A) (w old)

    changes : (A B : Set) (h : A → B) → ∀ w z →
              h (store A w z) ≡ store B (λ i → h (w i)) z
    changes A B h w = natural (λ _ → A) (λ _ → B) (λ _ → h) (w old)

    module Retained = P.Replay H store (λ _ _ f → f u)
        (λ A w → compute response (λ _ → A) (w old))

    split : Retained.Split
    split A r = (λ f → f u) , compute response (λ _ → A)

    -- The native constant section has exactly the same pointwise action.
    native : ∀ A w z → store A w z ≡ w old
    native A w = Read.agree (λ _ → A) (store A w) (λ _ → w old)
      (compute response (λ _ → A) (w old))

    -- This observation distinguishes the two generic inputs even
    -- though their two receiver coordinates are identical.
    detects : ¬ (store I (bind old inr) ≡ store I (bind shared inr))
    detects eq = Retained.old≠shared (Retained.embeds split I inr {old} {shared} eq)
