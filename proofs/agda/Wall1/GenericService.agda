{-# OPTIONS --safe --without-K #-}

module Wall1.GenericService where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.GenericSubstitutionNaturality
open import Wall1.SpecializeDiamond
import Wall1.ConsumerSyntax as K
import Wall1.CompositionSyntax as C
open import Wall1.ForkTree using (Tree; hole; point; fork; _[_])
open import Wall1.ForkFactor using (Slot; P; m; family; action; assign; substitute)
open import Wall1.ForkSyntax using (Live)
open import Wall1.GenericCall using (Source; observe; entries; preserve; reflect; recover; extract)
open import Wall1.SpecializeMaps using (_≃_; replace; apps)
open import Wall1.GenericImage as G using (external)
open import Wall1.GenericRight using (Right)
import Wall1.GenericOutput as O

private variable
  V W : Set
  t s : Tree
  g b a z : KTm V

stage : Tree → Sub Source V → Sub Source V
stage t σ = entries (action t (σ (free P))) (σ (free m)) (σ bound)

call : Tree → Sub Source V → KTm V
call t σ = observe (stage t σ)

-- The received part of the service. A reader of the reduct itself
-- needs neither the earlier source nor the route of substitution.
Delivered : Tree → KTm V → Set
Delivered t z = Σ _ (λ σ → call t σ ↠ z)

post : (ρ : Sub V W) (t : Tree) (σ : Sub Source V) →
       subst ρ (call t σ) ≡ call t (ρ ∘s σ)
post ρ t σ = cong (λ q → K.use q (subst ρ (σ (free m))) (subst ρ (σ bound)))
                  (external ρ t (σ (free P)))

closed : (ρ : Sub V W) (t : Tree) {z : KTm V} → Delivered t z → Delivered t (subst ρ z)
closed ρ t (σ , h) = (ρ ∘s σ) , change (post ρ t σ)
  (under (plug {σ = ρ} {τ = ρ} (λ i → stay (ρ i))) h)
  where
  change : ∀ {x y z : KTm _} → x ≡ y → x ↠ z → y ↠ z
  change refl p = p

-- Reading every forward reduct is already enough to enforce the
-- criterion. We need no commutation or extra congruence assumption.
record Partial (t s : Tree) : Set₁ where
  field
    run : ∀ {V} → KTm V → KTm V
    hits : ∀ {V} (σ : Sub Source V) {z} → call t σ ↠ z → call s σ ≈ run z

module DeliveredLaws {t s : Tree} (r : Partial t s) where
  open Partial r

  determined : ∀ (σ τ : Sub Source V) → call t σ ≈ call t τ → call s σ ≈ call s τ
  determined σ τ (meet z h k) = via (hits σ h) (back (hits τ k))

  required : G.Possible t s
  required = G.class (λ g h e →
    reflect (stage s (unit g)) (stage s (unit h))
      (determined (unit g) (unit h) (apps (apps (apps same e) same) same)) (free P))
    where
    unit : KTm V → Sub Source V
    unit g = entries g k-unit k-unit

  stable : (x y : KTm V) → Delivered t x → Delivered t y → x ≈ y → run x ≈ run y
  stable x y (σ , p) (τ , q) e = via (back (hits σ p))
    (via (determined σ τ (via (forward p) (via e (back (forward q))))) (hits τ q))

  natural : (ρ : Sub V W) (z : KTm V) → Delivered t z → subst ρ (run z) ≈ run (subst ρ z)
  natural ρ z (σ , h) = via (back (move ρ (hits σ h)))
    (via (by-eq (post ρ s σ)) (hits (ρ ∘s σ) (snd (closed ρ t (σ , h)))))

module Image {t : Tree} (d : Live t) (s : Tree) where
  run : KTm V → KTm V
  run z = K.use (G.retarget d s (extract z (free P))) (extract z (free m)) (extract z bound)

  succeeds : (σ : Sub Source V) {z : KTm V} → call t σ ↠ z → call s σ ≈ run z
  succeeds σ h = apps (apps (apps same
    (forward (G.replay d s _ (recover (stage t σ) h (free P)))))
      (forward (recover (stage t σ) h (free m))))
      (forward (recover (stage t σ) h bound))

  open DeliveredLaws {t} {s} (record { run = run ; hits = succeeds })
    public using () renaming (stable to respects; natural to commutes)

partial : G.Possible t s → Partial t s
partial {s = s} (G.live d) = record { run = Image.run d s ; hits = Image.succeeds d s }
partial (G.equal-trees refl) = record { run = λ z → z ; hits = λ σ h → forward h }

-- A generic reader is required at *all* applications, including
-- E P m u. It may compute any raw output, with no shape condition.
-- An update at the special application is still required.
record Total (t s : Tree) : Set₁ where
  field
    run : ∀ {V} → Sub Source V → KTm V
    stable : ∀ {V} (σ τ : Sub Source V) → σ ≃ τ → run σ ≈ run τ
    natural : ∀ {V W} (ρ : Sub V W) (σ : Sub Source V) →
              subst ρ (run σ) ≈ run (ρ ∘s σ)
    hits : ∀ {V} (σ : Sub Source V) → run (stage t σ) ≈ call s σ

-- Its value at the generic call represents every response.
generic : (r : Total t s) (σ : Sub Source V) →
          subst σ (Total.run r id-sub) ≈ Total.run r σ
generic r σ = Total.natural r σ id-sub

private
  rename-family : (t : Tree) → C.up (family P t) ≡ family (free P) t
  rename-family t = trans (cong C.up (sym (subst-id (family P t))))
    (trans (rename-subst-fusion free id-sub (family P t)) (F.change (k-var ∘ free) P t))
    where import Wall1.ForkFactor as F

  law : (t : Tree) → lift-sub (assign t) ≃ stage t id-sub
  law t (free P) = by-eq (rename-family t)
  law t (free m) = same
  law t bound = same

necessary : Total t s → Right t s
necessary {t} {s} r = O.required t s (Total.run r id-sub)
  (via (generic r (lift-sub (assign t)))
    (via (Total.stable r _ _ (law t)) (Total.hits r id-sub)))

private
  application : (c t : Tree) (g : KTm V) → action c (action t g) ≈ action (t [ c ]) g
  application c t g = via (by-eq (sym (cong (action c) (F.change σ P t))))
    (via (by-eq (sym (external σ c (family P t))))
      (via (move σ (substitute c t P)) (by-eq (F.change σ P (t [ c ])))))
    where
    import Wall1.ForkFactor as F
    σ : Sub Slot _
    σ _ = g

sufficient : Right t s → Total t s
sufficient {t} (c , refl) = record
  { run = call c
  ; stable = λ σ τ h → apps (apps (apps same
      (respect (λ p → lam unitTy (app (ren free p) (stay _))) (h (free P))))
      (h (free m))) (h bound)
  ; natural = λ ρ σ → by-eq (post ρ c σ)
  ; hits = λ σ → apps (apps (apps same (application c t (σ (free P)))) same) same
  }

-- A single extra obligation already tests genericity, even at a
-- *wrapped* input, as in the contextual application. The top answer
-- may be any term. Neither it nor the reader has to be E-headed.
record Square (t s : Tree) (f : KTm Source → KTm Source) : Set where
  constructor square
  field
    at-instance : f (O.output t) ≈ O.output s
    at-generic : subst (lift-sub (assign t)) (f (O.output hole)) ≈ f (O.output t)

forces : ∀ {f} → Square t s f → Right t s
forces {t} {s} {f} (square h e) = O.required t s (f (O.output hole)) (via e h)

private
  wrap : ∀ t → lift-sub (assign t) ∘s stage hole id-sub ≃ stage t id-sub
  wrap t (free P) = reflect (lift-sub (assign t) ∘s stage hole id-sub) (stage t id-sub)
    (via (O.special t hole) (by-eq (cong O.output (unit t)))) (free P)
    where open import Wall1.GenericRight using (unit)
  wrap t (free m) = same
  wrap t bound = same

extend : Total t s → Σ (KTm Source → KTm Source) (Square t s)
extend {t} {s} r = (λ z → Total.run r (extract z)) ,
  square (Total.hits r id-sub)
    (via (Total.natural r (lift-sub (assign t)) (stage hole id-sub))
         (Total.stable r _ _ (wrap t)))
