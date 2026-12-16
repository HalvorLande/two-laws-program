{-# OPTIONS --safe --without-K #-}

-- Lift the non-erasing test through a simultaneous dependent
-- assignment. Keep the arguments of each probe fresh. Replacing
-- earlier operations may differ from one probe to the next.
module Wall1.CoverAssignment where

open import Wall1.ReflectSyntax
open import Wall1.ReflectAssignment using (size; source)
open import Wall1.ReflectFresh
open import Wall1.ReflectCriterion using (arities; profile; module Result)
open import Wall1.ReflectBackend using (Lookup; add)
open import Wall1.ReflectLayout using (Layout)
open import Wall1.CoverBody using (Uses; hit; left; right; below; Both; covers)
open import Wall1.CoverImage using (Run; Choice; keep; change; allowed)
open import Wall1.CoverGuard using (Safe; above; reflect)
open import Wall1.CoverForward using (Presented)
import Wall1.CoverForward as F
import Wall1.ReflectCollapse as X
import Wall1.ReflectEta as E
import Wall1.ReflectFixed as P
import Wall1.ReflectReduction as D
import Wall1.ReflectSubject as H
import Wall1.SpecializeDiamond as S
import Wall1.CompositionSyntax as C
import LawV2.GenericSubstitutionNaturality as G
open G using (id; liftN-sub)

private variable
  V W : Set
  L : Lookup V
  α : V → Nat
  M : V → Set
  σ : Sub V V

later : (V → Set) → Lift V → Set
later M bound = K.Empty
  where import Wall1.ConsumerSyntax as K
later M (free i) = M i

lift-safe : ∀ {A} → Safe L M id → Safe (add L A) (later M) id
lift-safe h bound ()
lift-safe {L = L} {A = A} h (free i) m = above {L = L} {A = A} {x = i} (h i m)

shift : ∀ {x t} (r : V → W) → Uses x t → Uses (r x) (rename r t)
shift r hit = hit
shift r (left p) = left (shift r p)
shift r (right p) = right (shift r p)
shift r (below p) = below (shift (lift-ren r) p)

raise-choice : ∀ {x t} → Choice α M x t → Choice (P.extend α) (later M) (free x) (C.up t)
raise-choice keep = keep
raise-choice {α = α} (change m e (covers p a b)) = change m e
  (covers (P.ren r stable p) (shift r a) (shift r b))
  where
  r = lift-ren (lift-ren (free {V = _}))
  stable : ∀ x → P.extend (P.extend α) x ≡ P.extend (P.extend (P.extend α)) (r x)
  stable bound = refl
  stable (free bound) = refl
  stable (free (free i)) = refl

lift-run : Run α M σ → Run (P.extend α) (later M) (lift-sub σ)
lift-run h bound = keep
lift-run h (free i) = raise-choice (h i)

probe : ∀ {f} {γ : Env V} (As : List Expr) {B} →
        Safe L M id → Run α M σ → D.Strict L f (row γ As B) →
        Presented (arities (size As) α)
          (subst (liftN-sub (size As) σ) (E.probe (size As) f)) →
        Presented (arities (size As) α) (E.probe (size As) f)
probe {f = f} [] h r d p = reflect {t = f} h r d p
probe {γ = γ} (A ∷ As) {B} h r d p = probe {γ = bind γ} As {B}
  (lift-safe {A = emit γ A} h) (lift-run r) (H.fresh d) p

lift-allowed : ∀ n → F.Allowed α σ → F.Allowed (arities n α) (liftN-sub n σ)
lift-allowed zero h = h
lift-allowed (suc n) h = lift-allowed n (F.lift h)

module Test {Γ Ξ L h} (w : Layout Γ nil initial L) (b : Backend Ξ L h)
            (mark : Nat → Name → Set) (replace : Nat → Sub Name Name)
            (choices : ∀ i → Run (profile Γ) (mark i) (replace i))
            (guard : ∀ i → Safe L (mark i) id) where

  Passed : Set
  Passed = ∀ {i As B} → Slot Ξ i (decl As B) →
    Presented (arities (size As) (profile Γ))
      (subst (liftN-sub (size As) (replace i)) (E.probe (size As) (hidden (h i))))

  necessary : ∀ {σ} → Present Ξ h σ → Passed
  necessary {σ} p {i} {As} s =
    Gd.preserve {σ = liftN-sub (size As) (replace i)}
      (lift-allowed (size As) (allowed (choices i)))
      (_ , Result.Given.complete w b {σ} p s , exposes (p s))
    where import Wall1.CoverGuard as Gd

  panel : Passed → X.Panel Γ Ξ h
  panel p {i} {As} {B} s with probe {γ = source (hidden ∘ h) (view initial)} As {B}
    (guard i) (choices i) (checked b s) (p s)
  ... | u , shape , e = _ , P.forward (X.fixed (size As) (profile Γ)) shape ,
    S.move (X.collapse (size As)) e

  -- Includes uniqueness, actual MapTo and directed replay on both
  -- sides of a judgment, even where later types use earlier images.
  module Recover (p : Passed) where
    open X.Test.Passed w b (panel p) public using (images; presented; canonical; actual; normalize; replay)
