{-# OPTIONS --safe --without-K #-}

module Wall1.GenericOutput where

-- The candidate response is any raw term, with no restriction on its
-- head, termination or typing. Only its specialization is compared with
-- an E application. The comparison uses stock beta and projections.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.GenericSubstitutionNaturality
open import Wall1.SpecializeDiamond hiding (lift; pair)
open import Wall1.SpecializeMaps using (_≃_; apps)
open import Wall1.ForkTree using (Tree; hole; point; fork; _[_]; Builds; copy; const; node)
open import Wall1.ForkFactor as F using (Slot; P; m; assign; family)
open import Wall1.ForkKernels using (classify; open-path; ground)
open import Wall1.ForkSyntax using (Live; module Along)
open import Wall1.GenericCall using (Source; entries; observe; reflect; extract; unpack; Exposes; show)
open import Wall1.GenericRight as G using (Right; fill; unit)
import Wall1.CompositionSyntax as C
import Wall1.ConsumerSyntax as K

private variable
  t : Tree
  V : Set

-- The whole application has a preimage iff the three entries have
-- simultaneous preimages. No normal representatives, even of the
-- target, are needed here.
Preimage : Tree → Sub Source Slot → Set
Preimage t σ = Σ (Sub Source Slot) (λ ρ → (assign t ∘s ρ) ≃ σ)

private
  pinned : Builds point t → (c : Tree) → (t [ c ]) ≡ t
  pinned copy c = refl
  pinned const c = refl
  pinned (node h k) c = cong₂ fork (pinned h c) (pinned k c)

  -- The ground assignment is idempotent up to conversion. Applying
  -- it once more to a successful reply must fix every visible input.
  fixed : Builds point t → (z : KTm Slot) (σ : Sub Source Slot) →
          subst (assign t) z ≈ observe σ → Preimage t σ
  fixed {t} g z σ e = σ , reflect (assign t ∘s σ) σ
    (via (move (assign t) (back e)) (via (F.carry t t (assign t) keep z) e))
    where
    keep : (assign t ∘s assign t) ≃ assign t
    keep P = via (fill t t) (by-eq (cong (family P) (pinned g t)))
    keep m = same

module Path {t : Tree} (d : Live t) where
  module R = Along d

  private
    -- A read across the common reduct preserves the outer E spine.
    spine : ∀ {a b c x y : KTm Slot} → Exposes a b c x →
            R.Reads P x y → observe (extract y) ≡ y
    spine (show _ _ _) (R.ap (R.ap (R.ap R.g _) _) _) = refl

    after-hole : (assign t ∘s assign hole) ≃ assign t
    after-hole P = via (fill t hole) (by-eq (cong (family P) (unit t)))
    after-hole m = same

  lift : (z : KTm Slot) (σ : Sub Source Slot) →
         subst (assign t) z ≈ observe σ → Preimage t σ
  lift z σ (meet x h k) with R.through (R.initial z) h
  ... | y , r , f = extract y , reflect (assign t ∘s extract y) σ
    (via (move (assign t) (via (by-eq (spine (unpack k) r)) (back (forward f))))
         (via (F.carry hole t (assign t) after-hole z) (meet x h k)))

inputs : (t : Tree) (z : KTm Slot) (σ : Sub Source Slot) →
         subst (assign t) z ≈ observe σ → Preimage t σ
inputs t z σ h with classify t
... | ground g = fixed g z σ h
... | open-path d = Path.lift d z σ h

assemble : (t : Tree) (σ : Sub Source Slot) → Preimage t σ →
           Σ (KTm Slot) (λ z → subst (assign t) z ≈ observe σ)
assemble t σ (ρ , h) = observe ρ , Wall1.GenericCall.preserve (assign t ∘s ρ) σ h

-- The intended fresh application with an arbitrary tree argument in
-- its motive. The method and argument are the original variables.
output : Tree → KTm Source
output s = K.use (family (free P) s) (k-var (free m)) (k-var bound)

-- Cutting the fresh variable is enough for necessity. The result
-- does not depend on any particular method or argument on the right.
required-general : (t s : Tree) (z a b : KTm Source) →
  subst (lift-sub (assign t)) z ≈ K.use (family (free P) s) a b → Right t s
required-general t s z a b e = G.required t s (ρ (free P)) (h (free P))
  where
  σ = entries (family P s) (C.cut k-unit a) (C.cut k-unit b)
  close : subst (assign t) (C.cut k-unit z) ≈ observe σ
  close = via (by-eq (C.cut-subst (assign t) k-unit z))
    (via (move (C.one k-unit) e)
         (apps (apps (apps same (by-eq (F.change (C.one k-unit) (free P) s))) same) same))

  pair = inputs t (C.cut k-unit z) σ close
  ρ = fst pair
  h = snd pair

required : (t s : Tree) (z : KTm Source) →
           subst (lift-sub (assign t)) z ≈ output s → Right t s
required t s z = required-general t s z (k-var (free m)) (k-var bound)

private
  weaken : (t : Tree) → C.up (family P t) ≡ family (free P) t
  weaken t = trans (cong C.up (sym (subst-id (family P t))))
    (trans (rename-subst-fusion free id-sub (family P t))
           (F.change (k-var ∘ free) P t))

special : (t c : Tree) → subst (lift-sub (assign t)) (output c) ≈ output (t [ c ])
special t c = apps (apps (apps same e) same) same
  where
  e : subst (lift-sub (assign t)) (family (free P) c) ≈ family (free P) (t [ c ])
  e = via (by-eq (trans (F.change (lift-sub (assign t)) (free P) c)
                        (cong (F.action c) (weaken t))))
          (F.substitute c t (free P))

supply : (t s : Tree) → Right t s →
         Σ (KTm Source) (λ z → subst (lift-sub (assign t)) z ≈ output s)
supply t .(t [ c ]) (c , refl) = output c , special t c
