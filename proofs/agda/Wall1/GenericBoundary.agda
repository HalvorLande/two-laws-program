{-# OPTIONS --safe --without-K #-}

module Wall1.GenericBoundary where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (_,_)
open import LawV2.GenericSubstitutionNaturality
open import Wall1.SpecializeDiamond
open import Wall1.SpecializeMaps using (_≃_)
import Wall1.ConsumerSyntax as K
open import Wall1.ForkTree using (Tree; hole; point; fork; Builds)
open import Wall1.ForkFactor as F using (Slot; P; m; assign)
open import Wall1.ForkSyntax using (Live; right; root)
open import Wall1.GenericCall using (Source; observe; query; method; reflect; preserve)
open import Wall1.GenericService
open import Wall1.GenericFixed using (Same; domains; live-right)
open import Wall1.GenericImage using (live)
import Wall1.GenericOutput as O
import Wall1.GenericObservation as R

private variable
  V W : Set

-- Reuse the source with the supplied map. Substituting the section
-- once and replaying its three fields compute the same application.
reuse : (σ : Sub Source V) → subst σ (observe id-sub) ≡ observe σ
reuse σ = refl

domain : (σ : Sub Source V) → subst σ (method id-sub) ≡ method σ
domain σ = refl

result : (σ : Sub Source V) → subst σ (query id-sub) ≡ query σ
result σ = refl

serve : (t : Tree) (σ : Sub Source V) → subst σ (O.output t) ≡ call t σ
serve t σ = cong (λ g → K.use g (σ (free m)) (σ bound)) (F.change σ (free P) t)

again : (ρ : Sub V W) (t : Tree) (σ : Sub Source V) →
        subst ρ (subst σ (O.output t)) ≡ call t (ρ ∘s σ)
again ρ t σ = trans (cong (subst ρ) (serve t σ)) (post ρ t σ)

-- An edit preserving the method domain. It works on the entire
-- delivered fragment, including every later substitution.
L D : Tree
L = fork point hole
D = fork hole hole

pinned : Same L D
pinned = refl

common-domain = domains {t = L} {s = D} pinned

module Reader = Image {t = L} (right root) D

two-types : R.Solution L D
two-types = R.suffices pinned (live (right root))

actual : Delivered L (O.output L)
actual = id-sub , stop

-- The application used to demand the extra square is outside
-- this domain, even after allowing arbitrary stock conversion.
outside : (σ : Sub Source Source) → call L σ ≈ O.output hole → K.Empty
outside σ e = absurd (F.necessary ρ P (free P) L hole
  (via (by-eq (F.change ρ P L)) (reflect (stage L σ) (stage hole id-sub) e (free P))))
  where
  ρ : Sub Slot Source
  ρ _ = σ (free P)
  absurd : Builds L hole → K.Empty
  absurd ()

unequal : L ≡ D → K.Empty
unequal ()

no-square : ∀ {f} → Square L D f → K.Empty
no-square h = unequal (live-right (right root) pinned (forces h))

no-total : Total L D → K.Empty
no-total h = unequal (live-right (right root) pinned (necessary h))

-- Editing a forgotten intermediate stage can lose information even
-- with the *whole* composite. At point the two composites agree.
-- At hole one is variable and the other remains constant.
hold : Sub Source Source
hold = lift-sub (assign point)

same-composite : stage point id-sub ≃ stage point hold
same-composite = reflect (stage point id-sub) (stage point hold) (back (O.special point point))

private
  disagree : O.output hole ≈ O.output point → K.Empty
  disagree h with unique (F.clean (free P) hole) (F.clean (free P) point)
    (reflect (stage hole id-sub) (stage point id-sub) h (free P))
  ... | ()

lost-stage : call hole id-sub ≈ call hole hold → K.Empty
lost-stage h = disagree (via h (O.special point hole))

import Wall1.GenericPair as Y
import Wall1.GenericFixed as X

-- Even the extra method observation cannot extend any such solution
-- through the one generic pair.
no-pair-square : (r : R.Solution L D) → Y.Square r → K.Empty
no-pair-square r h = unequal (X.live (right root) (Y.forces r h))
