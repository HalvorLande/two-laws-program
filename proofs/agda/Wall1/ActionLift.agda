{-# OPTIONS --safe --without-K #-}

module Wall1.ActionLift where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.SelfContainmentGenerativity using (⊥; ¬_; cong; trans; sym; subst)
import Wall1.ActionClient as C

-- Passive access to an operation and a requirement that both
-- comparisons preserve the same actual output are different contracts.
-- The total space here is in the metatheory. No pair former or identity
-- type is assumed as a paid clause in the founding grammar.

module Field {A : Set} (F : A → Set) where
  Total = Σ A F

  Lift : {x y : A} → x ≡ y → F x → F y → Set
  Lift {x} {y} p v w = Σ ((x , v) ≡ (y , w)) (λ e → cong (fst {B = F}) e ≡ p)

  -- Once the source is fixed, the path determines the destination.
  unique : ∀ {x y} (p : x ≡ y) (v : F x) (w : F y) →
           Lift p v w → subst F p v ≡ w
  unique p v w (e , h) =
    trans (cong (λ q → subst F q v) (sym h)) (action e)
    where
    action : {a b : Total} (l : a ≡ b) → subst F (cong fst l) (snd a) ≡ snd b
    action refl = refl

  lift : ∀ {x y} (p : x ≡ y) (v : F x) (w : F y) →
         subst F p v ≡ w → Lift p v w
  lift refl v .v refl = refl , refl

  open-end : ∀ {x y} (p : x ≡ y) v → Lift p v (subst F p v)
  open-end p v = lift p v _ refl

  module Two {x y : A} (p q : x ≡ y) (v : F x) where
    Common = Σ (F y) (λ w → Σ (Lift p v w) (λ _ → Lift q v w))

    agrees : Common → subst F p v ≡ subst F q v
    agrees (w , l , r) = trans (unique p v w l) (sym (unique q v w r))

    common : subst F p v ≡ subst F q v → Common
    common e = subst F p v , open-end p v , lift q v _ (sym e)

    -- The same applies when an enriched result is observed only
    -- through a public map. A quotient may forget the distinction.
    same-reading : {O : Set} (read : F y → O) →
      (w z : F y) → Lift p v w → Lift q v z → read w ≡ read z →
      read (subst F p v) ≡ read (subst F q v)
    same-reading read w z left right eq = trans (cong read (unique p v w left))
      (trans eq (sym (cong read (unique q v z right))))

-- A single protected answer to the function-valued client rules
-- out action differences on every input of its domain.
module Protected {A : Set} {x y : A} (p q : x ≡ y) where
  module Client (F : A → Set) where
    module At = C.At x y
    module S = Field.Two (At.Arrow F) p q (At.launch F)

    evaluate : ∀ {z} (e : x ≡ z) (v : F x) →
               subst (At.Arrow F) e (At.launch F) v ≡ subst F e v
    evaluate refl _ = refl

    determined : S.Common → ∀ v → subst F p v ≡ subst F q v
    determined c v = trans (sym (evaluate p v))
      (trans (cong (λ d → d v) (S.agrees c)) (evaluate q v))

    incompatible : ∀ v → ¬ (subst F p v ≡ subst F q v) → S.Common → ⊥
    incompatible v ne c = ne (determined c v)

  -- With unrestricted families, a single anchored test suffices.
  -- This is a conditional limit, not a source of that test at B3.
  module Paths = Client (x ≡_)

  same : Paths.S.Common → p ≡ q
  same c = trans (sym (extract p)) (trans (Paths.determined c refl) (extract q))
    where
    extract : ∀ {z} (e : x ≡ z) → subst (x ≡_) e refl ≡ e
    extract refl = refl

  forces : ((F : A → Set) → Client.S.Common F) → p ≡ q
  forces preserved = same (preserved (x ≡_))

  converse : p ≡ q → (F : A → Set) → Client.S.Common F
  converse e F = Client.S.common F (cong (λ t → subst (C.At.Arrow x y F) t (λ v → v)) e)
