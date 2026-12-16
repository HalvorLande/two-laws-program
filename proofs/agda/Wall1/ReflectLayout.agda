{-# OPTIONS --safe --without-K #-}

-- What a backend variable lookup must say in a translated telescope.
-- No lookup stability or reflection of *term* typing is assumed.
module Wall1.ReflectLayout where

open import Wall1.ReflectSyntax
open import Wall1.ReflectBackend using (Lookup; add; _×_)
open import Wall1.ReflectFusion hiding (renamed)
open import Wall1.ReflectReadback using (renamed)
import Wall1.CompositionSyntax as C
import Wall1.ReturnSyntax as R
import Wall1.SpecializeDiamond as S
import LawV2.GenericSubstitutionNaturality as G
open S using (_≈_)

private variable V : Set

Local : R.Tel → Frame V → Nat → KTm V → Set
Local Δ F i T = Σ _ (λ A → Var Δ i A × Face A × (T ≈ code F A))

Global : Context → Frame V → Nat → KTm V → Set
Global Γ F i T = Σ _ (λ As → Σ _ (λ B → Slot Γ i (decl As B) × Faces As × Face B ×
                 (T ≈ row (clear (view F)) As B)))

record Layout (Γ : Context) (Δ : R.Tel) (F : Frame V) (L : Lookup V) : Set where
  constructor layout
  field
    positions : ∀ i T → L (position F i) T → Local Δ F i T
    globals : ∀ i T → L (global F i) T → Global Γ F i T
open Layout public

-- This explicit lookup uses absolute slot names and the usual local
-- indices. A supplied signature must actually be a surface signature.
table : Context → R.Tel → Frame V → Lookup V
table Γ Δ F v with read F v
... | pos i = Local Δ F i
... | slot i = Global Γ F i

standard : ∀ Γ Δ (F : Frame V) → Layout Γ Δ F (table Γ Δ F)
positions (standard Γ Δ F) i T rewrite back-l F i = λ p → p
globals (standard Γ Δ F) i T rewrite back-g F i = λ p → p

up-eq : ∀ {a b : KTm V} → a ≈ b → C.up a ≈ C.up b
up-eq = S.respect (S.ren free)

-- Lift all prior slot types through the new variable. Clearing
-- removes caller locals, never a formal argument of the declaration.
up-row : ∀ (F : Frame V) As B → C.up (row (clear (view F)) As B) ≡
  row (clear (view (fresh F))) As B
up-row F As B = trans (G.rename-as-subst free _)
  (row-fuse (up-match (clear (view F))) As B)

up-local : ∀ (F : Frame V) A → C.up (code F A) ≡ code (fresh F) (ren suc A)
up-local F A = trans (sym (weak (view F) A)) (binder F (ren suc A))

-- The same extension proof works if a domain in the backend is
-- merely convertible to the compiled one.
extend-layout : ∀ {Γ Δ} {F : Frame V} {L A B} → Layout Γ Δ F L → Face A →
  B ≈ code F A → Layout Γ (Δ ▹ A) (fresh F) (add L B)
positions (extend-layout {F = F} {A = A} w a e) zero T h =
  ren suc A , here , renamed suc a , S.via (S.back h)
    (S.via (up-eq e) (S.by-eq (up-local F A)))
positions (extend-layout {F = F} w a e) (suc i) T (D , h , k) with positions w i D h
... | B , v , b , t = ren suc B , there v , renamed suc b ,
  S.via (S.back k) (S.via (up-eq t) (S.by-eq (up-local F B)))
globals (extend-layout {F = F} w a e) i T (D , h , k) with globals w i D h
... | As , B , s , as , b , t = As , B , s , as , b ,
  S.via (S.back k) (S.via (up-eq t) (S.by-eq (up-row F As B)))
