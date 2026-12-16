{-# OPTIONS --safe --without-K #-}

module Wall1.SpecializeMaps where

-- A conversion between two assignments survives both composition
-- directions, even in open predicates and under arbitrary binders.
open import Agda.Builtin.Equality using (_≡_; refl)
open import LawV2.GenericSubstitutionNaturality
open import Wall1.SpecializeDiamond
import Wall1.CompositionSyntax as C
open EqContract using (lhs; rhs; ty)

private variable
  V W Z : Set
  a b c d : KTm V
  σ σ′ : Sub V W
  τ τ′ : Sub W Z

infix 4 _≃_ _≋_
_≃_ : Sub V W → Sub V W → Set
σ ≃ τ = ∀ x → σ x ≈ τ x

raised : σ ≃ σ′ → lift-sub σ ≃ lift-sub σ′
raised h bound = same
raised h (free x) = respect (ren free) (h x)

apps : a ≈ b → c ≈ d → k-app a c ≈ k-app b d
apps {b = b} {c = c} h k =
  via (respect (λ p → app p (stay c)) h) (respect (app (stay b)) k)

-- No assumption of a finite domain for the maps or of a uniform bound
-- on reduction lengths across their entries.
replace : σ ≃ σ′ → (t : KTm _) → subst σ t ≈ subst σ′ t
replace h (k-var x) = h x
replace h (k-sort _) = same
replace h (k-global _) = same
replace h k-unit = same
replace h k-unit-ty = same
replace {σ = σ} {σ′} h (k-pi A b) = via
  (respect (λ p → pi p (stay (subst (lift-sub σ) b))) (replace h A))
  (respect (pi (stay (subst σ′ A))) (replace (raised h) b))
replace {σ = σ} {σ′} h (k-sigma A b) = via
  (respect (λ p → sig p (stay (subst (lift-sub σ) b))) (replace h A))
  (respect (sig (stay (subst σ′ A))) (replace (raised h) b))
replace {σ = σ} {σ′} h (k-lam A b) = via
  (respect (λ p → lam p (stay (subst (lift-sub σ) b))) (replace h A))
  (respect (lam (stay (subst σ′ A))) (replace (raised h) b))
replace h (k-app a b) = apps (replace h a) (replace h b)
replace {σ = σ} {σ′} h (k-pair A a b) = via
  (respect (λ p → pair p (stay (subst σ a)) (stay (subst σ b))) (replace h A))
  (via (respect (λ p → pair (stay (subst σ′ A)) p (stay (subst σ b))) (replace h a))
       (respect (pair (stay (subst σ′ A)) (stay (subst σ′ a))) (replace h b)))
replace h (k-fst a) = respect first (replace h a)
replace h (k-snd a) = respect second (replace h a)

both : {σ τ : Sub V W} {a b : KTm V} → σ ≃ τ → a ≈ b → subst σ a ≈ subst τ b
both {σ = σ} {b = b} h q = via (move σ q) (replace h b)

compose : {σ σ′ : Sub V W} {τ τ′ : Sub W Z} → σ ≃ σ′ → τ ≃ τ′ → τ ∘s σ ≃ τ′ ∘s σ′
compose p q x = both q (p x)

-- A normalized representative is an input witness, never a claim of
-- strong normalization of raw lambda terms.
record Image (t : KTm V) : Set where
  constructor image
  field
    nf : KTm V
    normal : Normal nf
    correct : t ≈ nf
open Image public

equal : {x y : KTm V} → x ≈ y → (p : Image x) (q : Image y) → nf p ≡ nf q
equal h p q = unique (normal p) (normal q) (via (back (correct p)) (via h (correct q)))

-- Cache any intermediate representative, replace the later substitution
-- by a pointwise convertible one, and even normalize the composite map.
-- Both final normal outputs have to be literally identical.
square : (σ : Sub V W) {τ τ′ : Sub W Z} {ρ : Sub V Z} →
  τ ≃ τ′ → τ′ ∘s σ ≃ ρ → (t : KTm V) {saved : KTm W} → subst σ t ≈ saved →
  (seq : Image (subst τ saved)) (direct : Image (subst ρ t)) → nf seq ≡ nf direct
square σ {τ′ = τ′} e h t cache = equal (via (both e (back cache))
  (via (by-eq (subst-comp τ′ σ t)) (replace h t)))

-- No open term query adds discrimination after pointwise agreement.
-- The converse only needs the variable tests, when these are licensed.
all-queries : {σ τ : Sub V W} → (∀ t → subst σ t ≈ subst τ t) → σ ≃ τ
all-queries e x = e (k-var x)

record _≋_ (e f : EqContract V) : Set where
  constructor triple
  field
    left : lhs e ≈ lhs f
    right : rhs e ≈ rhs f
    type : ty e ≈ ty f
open _≋_ public

along : {σ τ : Sub V W} {e f : EqContract V} → σ ≃ τ → e ≋ f → subst-eq σ e ≋ subst-eq τ f
along h (triple l r t) = triple (both h l) (both h r) (both h t)

-- All dependent one-hole continuations are covered. Freeze the context
-- and change only the value supplied for the last variable.
fill : {a b : KTm V} → a ≈ b → (t : KTm (Lift V)) → C.cut a t ≈ C.cut b t
fill {a = a} {b} h = replace {σ = C.one a} {σ′ = C.one b}
  (λ { bound → h ; (free _) → same })

continue : {a b : KTm V} {t u : KTm (Lift V)} → a ≈ b → t ≈ u → C.cut a t ≈ C.cut b u
continue {a = a} {u = u} p q = via (move (C.one a) q) (fill p u)

-- Full dependent predicate, a source proof and an unchanged subject.
-- This is a record of requested types, not authority for a new judgment.
record Frame (V : Set) : Set where
  constructor triple-of
  field source-type target-type subject : KTm V
open Frame public

frame : EqContract V → KTm (Lift V) → KTm V → Frame V
frame e D v = triple-of (C.cut (lhs e) D) (C.cut (rhs e) D) v

on-frame : Sub V W → Frame V → Frame W
on-frame σ (triple-of a b v) = triple-of (subst σ a) (subst σ b) (subst σ v)

record Equivalent (x y : Frame V) : Set where
  constructor agrees
  field
    starts : source-type x ≈ source-type y
    stops : target-type x ≈ target-type y
    evidence : subject x ≈ subject y
open Equivalent public

frame-law : (σ : Sub V W) (e : EqContract V) (D : KTm (Lift V)) (v : KTm V) → on-frame σ (frame e D v) ≡
  frame (subst-eq σ e) (subst (lift-sub σ) D) (subst σ v)
frame-law σ e D v = cong₃ triple-of (C.cut-subst σ (lhs e) D) (C.cut-subst σ (rhs e) D) refl

frame-respects : {e f : EqContract V} {D F : KTm (Lift V)} {v w : KTm V} →
  e ≋ f → D ≈ F → v ≈ w → Equivalent (frame e D v) (frame f F w)
frame-respects (triple l r t) p q = agrees (continue l p) (continue r p) q
