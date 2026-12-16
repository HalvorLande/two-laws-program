{-# OPTIONS --safe --without-K #-}

-- A receiver only returns a value. The verifier holds the reference
-- and checks one true equation at the corresponding history. There
-- are no negative requests and no crossed pairs in the contract.
module Wall1.PositiveReplay where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (zero)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Unit using (⊤; tt)
open import LawV2.SelfContainmentGenerativity using
  (¬_; _×_; _,_; ⊥-elim; inl; inr; _⊎_; Fin; Injective; fin-inj-le; _≤_)
open import Wall1.OpenNormalization hiding (replay)
open import Wall1.DirectedEvidence using (_↝_)
open import Wall1.TerminalRecovery using (U; _[_]; congruent; collapse)
open import Wall1.AdaptiveChecks using (Live; Hit; test; tag; live-tag; distinct-tag)
open import Wall1.TiedEvidence using (inspect)
import Wall1.FixedIndices as F
import Wall1.ReboundCheck as D

-- With only the answer in scope every equation holds at the point.
blind : ∀ a b → a [ star ] ≈ b [ star ]
blind a b = join (collapse a same) (back (collapse b same))

module Law (h : F.x ↝ F.y) (A B : Body zero)
           (required : Hit A B (F.response h z)) where
  H = F.response h

  private
    identity′ : ∀ p → p [ z ] ≈ p
    identity′ star = same
    identity′ z = same
    identity′ (R a b) = under (identity′ a) (identity′ b)

    generic′ : H z ≈ F.pattern-of h
    generic′ = join (identical (F.instantiate h z)) (identity′ (F.pattern-of h))

  nonpoint : Live (H z)
  nonpoint p = F.active h (join (back generic′) p)

  action : ∀ t → H t ≈ H z [ t ]
  action t = join (identical (F.instantiate h t)) (back (congruent generic′ t))

  Pass : U → U → Set
  Pass = D.Check A B

  -- Even an empty record suffices if the receiver gets the reference.
  echo : ∀ t → Pass t (H t)
  echo t = D.change A B t (back (action t)) (D.move A B (H z) t required)

  -- No record or reference is needed on the point branch.
  cheap : Hit A B star → ∀ t → Pass t star
  cheap p t = D.move A B star t p

  module Strict (reject : ¬ Hit A B star) where
    private
      module W = D.Witness A B (H z) star nonpoint required reject

    exact : ∀ t r → Live t → Pass t r → r ≈ H t
    exact t r live p with inspect r
    ... | inl e = ⊥-elim (reject (D.reflect A B star t live (D.change A B t e p)))
    ... | inr l = join (W.isolates t r live l p) (back (action t))

    -- One joint positive equation at generic input suffices for any
    -- candidate respecting substitution, including at the point.
    generic-only : ∀ r → Hit A B r → ∀ t → r [ t ] ≈ H t
    generic-only r hit t = join (congruent at-name t) (back (action t))
      where
      at-name : r ≈ H z
      at-name = exact z r D.z-live (D.change A B z (identity′ r) (D.move A B r z hit))

    -- Arbitrary external decoders. The returned value, unlike the
    -- equation tested after its delivery, may only depend on the record.
    module Reader {State : Set} (save : U → State) (output : State → U)
                  (ok : ∀ t → Live t → Pass t (output (save t))) where
      separate : ∀ v w → Live v → Live w → save v ≡ save w → v ≈ w
      separate v w l r e = F.reflects h v w
        (join (back (exact v _ l (ok v l))) (join (same-output e) (exact w _ r (ok w r))))
        where
        same-output : ∀ {i j} → i ≡ j → output i ≈ output j
        same-output refl = same

    -- Only finitely many positive checks need be assumed for this bound.
    finite : ∀ {m k} (save : Fin m → Fin k) (output : Fin k → U) →
      (∀ i → Pass (tag i) (output (save i))) → m ≤ k
    finite {m} save output ok = fin-inj-le save inj
      where
      inj : Injective save
      inj {i} {j} e = distinct-tag i j (F.reflects h _ _
        (join (back (exact (tag i) _ (live-tag i) (ok i)))
          (join (same-output e) (exact (tag j) _ (live-tag j) (ok j)))))
        where
        same-output : ∀ {i j} → i ≡ j → output i ≈ output j
        same-output refl = same

  -- The branch is decidable by ONE extra evaluation at the point.
  classify : (∀ t → Pass t star) ⊎ (∀ t r → Live t → Pass t r → r ≈ H t)
  classify with test A B star
  ... | inl yes = inl (cheap yes)
  ... | inr no = inr (Strict.exact no)

module Example (h : F.x ↝ F.y) where
  open D.Program h using (lhs; rhs; yes)
  module P = Law h lhs rhs yes

  strict : ¬ Hit lhs rhs star
  strict p = P.nonpoint (join (back (identical (embedded (F.response h z) star star)))
    (join (back p) (beta _)))

  module Required = P.Strict strict

-- Any finite list of positive equation ports on the same reply.
-- Each port must hold at the preselected generic output.
module Bundle (h : F.x ↝ F.y) where
  data Port : Set where
    eq : ∀ A B → Hit A B (F.response h z) → Port

  All : List Port → U → U → Set
  All [] t r = ⊤
  All (eq A B _ ∷ ps) t r = D.Check A B t r × All ps t r

  replay : ∀ ps t → All ps t (F.response h t)
  replay [] _ = tt
  replay (eq A B p ∷ ps) t = Law.echo h A B p t , replay ps t

  classify : ∀ ps → (∀ t → All ps t star) ⊎
             (∀ t r → Live t → All ps t r → r ≈ F.response h t)
  classify [] = inl (λ t → tt)
  classify (eq A B p ∷ ps) with Law.classify h A B p
  ... | inr exact = inr (λ { t r l (e , _) → exact t r l e })
  ... | inl cheap with classify ps
  ...   | inl rest = inl (λ t → cheap t , rest t)
  ...   | inr exact = inr (λ { t r l (_ , e) → exact t r l e })
