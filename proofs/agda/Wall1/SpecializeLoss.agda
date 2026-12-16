{-# OPTIONS --safe --without-K #-}

module Wall1.SpecializeLoss where

-- The complete normalized list after changing the family. Only
-- equality of the displayed atoms is observed, not their derivations.
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.List as L using (List)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.GenericSubstitutionNaturality hiding (Fin; fzero; fsuc)
open import LawV2.SelfContainmentGenerativity using (Fin; _≤_; Injective)
open import Wall1.SpecializeDiamond hiding (move)
open import Wall1.SpecializeMaps
open import Wall1.SpecializeChain
open import Wall1.SpecializeCode hiding (decode; back)
open import Wall1.SpecializeFiber using (module Fixed; spell)
open import Wall1.SpecializeChange
open import Wall1.SpecializeMotive using (Mode; bare; moving; frozen)
import Wall1.SpecializeInert as I
import Wall1.ConsumerSyntax as K
import Wall1.CompositionSyntax as C

private variable
  V W D : Set
  n k : Nat
  r : Profile

record Reading (h : KTm V) (D : Set) : Set where
  constructor reading
  field
    code : Mode → D
    value : D → KTm V
    clean : ∀ d → Normal (value d)
    result : ∀ i → actual h i ≈ value (code i)
    apart : Injective value
open Reading

-- These three profiles concern normal motives of Unit domain.
retain : (h : KTm V) → Normal h → (I.Lambda h → K.Empty) → Reading h Mode
retain h e u = reading id (actual h) O.clean (λ _ → same) (λ {x y} → O.distinguish x y)
  where module O = Opaque h e u

partial : (t : KTm (Lift V)) → Normal t → (t ≡ project t → K.Empty) →
          Reading (k-lam k-unit-ty t) Bool
partial t n d = reading bit B.value B.normal B.answer (λ {x y} → B.different d x y)
  where module B = Body t n

erase : (t : KTm (Lift V)) → Normal t → t ≡ project t → Reading (k-lam k-unit-ty t) ⊤
erase t n e = reading (λ _ → tt) (λ _ → B.h) (λ _ → B.normal false) (B.erased e)
                       (λ { {tt} {tt} _ → refl })
  where module B = Body t n

module After {V W D : Set} (p : V) (r : Profile) (b : KTm V) (ok : Normal b)
             (σ : Sub V W) (u : Image (σ p)) (m : Image (subst σ b))
             (view : Reading (nf u) D) where
  module F = Fixed p r

  letter : Digit r → D
  letter d = code view (mode d)

  key : Word r n → List D
  key [] = L.[]
  key (d ∷ w) = letter d L.∷ key w

  render : List D → KTm W
  render L.[] = nf m
  render (d L.∷ w) = redex (value view d) (render w)

  clean-list : ∀ w → Normal (render w)
  clean-list L.[] = normal m
  clean-list (d L.∷ w) = normal-call (clean view d) (clean-list w)

  private
    split : ∀ {a b c d : KTm W} → redex a b ≡ redex c d → Σ (a ≡ c) (λ _ → b ≡ d)
    split refl = refl , refl

  distinguish : (w z : Word r n) → render (key w) ≡ render (key z) → key w ≡ key z
  distinguish [] [] eq = refl
  distinguish (d ∷ w) (e ∷ v) eq =
    cong₂ L._∷_ (apart view (fst (split eq))) (distinguish w v (snd (split eq)))

  correct-image : ∀ (w : Word r n) → subst σ (F.build w b) ≈ render (key w)
  correct-image [] = correct m
  correct-image (d ∷ w) = apps (apps (apps same l) (correct-image w)) same
    where
    l = via (by-eq (subst-law σ p (mode d)))
      (via (changed (correct u) (mode d)) (result view (mode d)))

  start : ∀ (w : Word r n) → Image (subst σ (F.build w b))
  start w = image (render (key w)) (clean-list (key w)) (correct-image w)

  -- Equality of the new normal starts iff equality letter by letter.
  forward-key : ∀ (w z : Word r n) → key w ≡ key z → nf (start w) ≡ nf (start z)
  forward-key w z = cong render

  backward-key : ∀ (w z : Word r n) → nf (start w) ≡ nf (start z) → key w ≡ key z
  backward-key w z = distinguish w z

  computed : Word r n → List (Atom W)
  computed w = decode (nf (start w)) (nf m)

  reissues : (w : Word r n) → Reissues (map-list (send σ) (F.packets-of w b)) (computed w)
  reissues w = recover (start w) m (push σ (F.valid w ok))

  same-list : ∀ (w z : Word r n) → key w ≡ key z → computed w ≡ computed z
  same-list w z h = cong (λ a → decode a (nf m)) (forward-key w z h)

  -- No later substitution can undo a collision in stock observations.
  later : ∀ (w z : Word r n) → key w ≡ key z →
          ∀ {Z} (τ : Sub W Z) → subst τ (subst σ (F.build w b)) ≈ subst τ (subst σ (F.build z b))
  later w z e τ = Wall1.SpecializeDiamond.move τ
    (via (correct-image w) (via (by-eq (forward-key w z e)) (back (correct-image z))))

  -- When the letter is injective even the new normalized start identifies
  -- the old word, assuming the common method and length.
  intact : Injective letter → (w z : Word r n) → key w ≡ key z → w ≡ z
  intact h [] [] e = refl
  intact h (d ∷ w) (f ∷ z) e = cong₂ _∷_ (h (head e)) (intact h w z (tail e))
    where
    head : ∀ {a b : D} {x y} → a L.∷ x ≡ b L.∷ y → a ≡ b
    head refl = refl
    tail : ∀ {a b : D} {x y} → a L.∷ x ≡ b L.∷ y → x ≡ y
    tail refl = refl

  -- Reader sees the complete reissued sequence and the finite record.
  -- For a constant reading the lower bound is unchanged.
  lost : (∀ x y → letter x ≡ letter y) → (w z : Word r n) → key w ≡ key z
  lost h [] [] = refl
  lost h (d ∷ w) (e ∷ z) = cong₂ L._∷_ (h d e) (lost h w z)

  extra : (∀ x y → letter x ≡ letter y) → (save : Word r n → Fin k) →
          (read : Fin k → List (Atom W) → KTm V) →
          (∀ w → read (save w) (computed w) ≈ F.build w b) → size r n ≤ k
  extra h save read e = lower save inj
    where
    inj : Injective save
    inj {w} {z} q = F.injective b (unique (F.clean-start w ok) (F.clean-start z ok)
      (via (back (e w)) (via (by-eq (cong₂ read q (same-list w z (lost h w z)))) (e z))))
