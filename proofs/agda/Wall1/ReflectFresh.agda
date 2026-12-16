{-# OPTIONS --safe --without-K #-}

-- Lifting through genuinely dependent parameter types. Every hidden
-- image is checked in the target prefix before supplied inputs arrive.
module Wall1.ReflectFresh where

open import Wall1.ReflectSyntax hiding (back)
open import Wall1.ReflectAssignment
open import Wall1.ReflectFusion using (Matches; both; fuse; binder; ext)
open import Wall1.ReflectLayout using (Layout; extend-layout)
open import Wall1.ReflectBackend using (Lookup; add; _×_)
open import Wall1.ReflectTyping using (reflect)
open import Wall1.ReflectReadback using (clean; faithful)
import Wall1.CompositionSyntax as C
import Wall1.ReturnSyntax as R
import Wall1.ReflectEta as E
import Wall1.ReflectReduction as D
import Wall1.ReflectSubject as H
import Wall1.SpecializeDiamond as S
import LawV2.GenericSubstitutionNaturality as G
open S using (_≈_; via; by-eq; back)
open G using (LiftN; liftN-sub)

private variable V : Set

walk : (n : Nat) → Frame V → Frame (LiftN n V)
walk zero F = F
walk (suc n) F = walk n (fresh F)

-- A generic presentation determines a unique actual surface body.
record Body (F : Frame V) (n : Nat) (f : KTm V) (e : Expr) : Set where
  constructor body
  field
    face : Face e
    exposes : E.probe n f ≈ code (walk n F) e
open Body public

unique : ∀ {F : Frame V} {n f e a} → Body F n f e → Body F n f a → e ≡ a
unique {F = F} {n} x y = faithful (walk n F) (face x) (face y)
  (via (back (exposes x)) (exposes y))

-- The old local names in the initial frame are reserved for running
-- under a binder. Slot assignments in this prefix mention slots only.
-- Therefore padding outside the formal argument stack is immaterial.
erase : Sub Name Name
erase (slot i) = k-var (slot i)
erase (pos _) = k-unit

erase-law : ∀ {W : Set} n (F : Frame V) {s : Sub V W} {γ} → Matches s (view F) γ →
  Matches (liftN-sub n s) (view (walk n F)) (many n γ)
erase-law zero F h = h
erase-law (suc n) F {s} {γ} h = erase-law n (fresh F) {lift-sub s} {bind γ}
  (both (λ i → cong C.up (Matches.heads h i))
        (λ { zero → refl ; (suc i) → cong C.up (Matches.args h i) }))

hidden : KTm Nat → KTm Name
hidden = rename slot

unchanged : ∀ f → subst erase (hidden f) ≡ hidden f
unchanged f = trans (G.subst-rename-fusion erase slot f) (sym (G.rename-as-subst slot f))

pad-body : ∀ {n f e} → Body initial n (hidden f) e →
  E.probe n (hidden f) ≈ emit (many n (clear (view initial))) e
pad-body {n} {f} {e} h =
  via (by-eq (cong (E.probe n) (sym (unchanged f))))
  (via (by-eq (sym (E.probe-map n erase (hidden f))))
    (via (S.move (liftN-sub n erase) (exposes h))
      (by-eq (fuse (erase-law n initial {erase} {clear (view initial)}
        (both (λ _ → refl) (λ _ → refl))) e))))

-- A product assembled by repeated bind is the one obtained by
-- compiling an extended source context, including beneath motives.
row-ext : ∀ {γ δ : Env V} → (∀ i → head γ i ≡ head δ i) →
          (∀ i → arg γ i ≡ arg δ i) → ∀ As B → row γ As B ≡ row δ As B
row-ext h k [] B = ext h k B
row-ext h k (A ∷ As) B = cong₂ k-pi (ext h k A)
  (row-ext (λ i → cong C.up (h i)) (λ { zero → refl ; (suc i) → cong C.up (k i) }) As B)

unroll : ∀ {Γ Δ} {F : Frame V} {L As B f e} →
  Layout Γ Δ F L → Faces As → Face B →
  D.Strict L f (row (view F) As B) → Body F (size As) f e →
  Der basic Γ (extend Δ As) e B
unroll {F = F} w []ᶠ b d (body a eq) =
  reflect w a b (D.embed (H.expose d eq (clean F a)))
unroll {F = F} {B = B} w (_∷ᶠ_ {A} {As} a as) b d (body term eq) =
  unroll (extend-layout w a S.same) as b
    (D.change (H.fresh d) (by-eq (row-ext (λ _ → refl) (λ { zero → refl ; (suc _) → refl }) As B))) (body term eq)

-- No derivation for the images is included in Backend. Its types
-- use the hidden functions H everywhere earlier slots are called.
record Backend (Ξ : Context) (L : Lookup Name) (H₀ : Nat → KTm Nat) : Set where
  field
    formed : ∀ {i As B} → Slot Ξ i (decl As B) → AllSat Ξ As × Sat Ξ B
    checked : ∀ {i As B} → Slot Ξ i (decl As B) →
      D.Strict L (hidden (H₀ i)) (row (source (hidden ∘ H₀) (view initial)) As B)
open Backend public

Present : Context → (Nat → KTm Nat) → Images → Set
Present Ξ H₀ σ = ∀ {i As B} → Slot Ξ i (decl As B) →
  Body initial (size As) (hidden (H₀ i)) (σ i)

exposure : ∀ {Ξ H₀ σ} → Present Ξ H₀ σ →
  Exposure Ξ (hidden ∘ H₀) (view initial) σ
test (exposure {H₀ = h} p) {i} s = pad-body {f = h i} (p s)
visible (exposure p) s = face (p s)

-- The hypotheses contain neither source judgments for the bodies
-- nor agreement of stored functions with their eta expansions.
lift-params : ∀ σ Δ As → image σ (extend Δ As) ≡ extend (image σ Δ) (acts σ As)
lift-params σ Δ [] = refl
lift-params σ Δ (A ∷ As) = lift-params σ (Δ ▹ A) As

convert-size : ∀ {n m f e} → n ≡ m → Body initial n f e → Body initial m f e
convert-size refl h = h

reconstruct : ∀ {Γ Ξ L h σ} → Layout Γ nil initial L →
  Backend Ξ L h → Present Ξ h σ → MapTo basic Γ Ξ σ
reconstruct {Γ} {Ξ} {L} {h} {σ} w b p = bodies prove
  where
  seen = exposure {Ξ} {h} {σ} p

  prove : ∀ {i As B} → Slot Ξ i (decl As B) →
    Der basic Γ (image σ (params As)) (σ i) (act σ B)
  prove {i} {As} {B} s with formed b s
  ... | a , u rewrite lift-params σ nil As =
    unroll w (surfaces seen a) (surface seen u)
      (D.change (checked b s) (domains seen a u))
      (convert-size (same-size σ As) (p s))
