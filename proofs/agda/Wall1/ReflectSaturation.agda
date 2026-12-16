{-# OPTIONS --safe --without-K #-}

-- Converse to shape readback. A mere Face carries neither saturation
-- nor even the scope of its variable names. Backend typing against a
-- public type supplies the information for every argument recursively.
module Wall1.ReflectSaturation where

open import Wall1.ReflectSyntax hiding (back)
open import Wall1.ReflectBackend
open import Wall1.ReflectLayout
open import Wall1.ReflectTyping using
  (Trail; stop; step; peel; stack; stack-step; stack-law; absurd; incompatible)
open import Wall1.ReflectReadback using (All; plugged; pushed)
open import Wall1.ReflectFusion using (at; binder)
open import Wall1.ReflectShape using (Total; spine; empty-stack; Spelled)
import Wall1.CompositionSyntax as C
import Wall1.ReflectFixed as P
import Wall1.SpecializeDiamond as S
open S using (_≈_; via; by-eq; back)

private variable V W : Set

count : List Expr → Nat
count [] = 0
count (_ ∷ as) = suc (count as)

record Profile (Γ : Context) (F : Frame V) (α : V → Nat) : Set where
  field
    nullary : ∀ i → α (position F i) ≡ 0
    slots : ∀ {i As B} → Slot Γ i (decl As B) → α (global F i) ≡ count As
open Profile public

up : ∀ {Γ} {F : Frame V} {α} → Profile Γ F α → Profile Γ (fresh F) (P.extend α)
nullary (up h) zero = refl
nullary (up h) (suc i) = nullary h i
slots (up h) s = slots h s

private
  index : ∀ {α : V → Nat} {i n} → α i ≡ n → P.Public α n (k-var i)
  index refl = P.name _

mutual
  saturated : ∀ {Γ Δ} {F : Frame V} {L α e A} →
              Layout Γ Δ F L → Profile Γ F α → Face e → Face A →
              Has L (code F e) (code F A) → P.Public α 0 (code F e)
  saturated w p universe t h = P.level
  saturated w p owner t h = P.unit
  saturated w p star t h = P.star
  saturated w p (variable′ {i}) t h = index (nullary p i)
  saturated {F = F} w p (named {i} {as} u) t h
    with peel F {f = k-var (global F i)} as h
  ... | _ , ref v eq , s with globals w i _ v
  ...   | As , B , d , ds , b , start =
    consume w p {ρ = pad} (λ _ → star) ds u b t (via (back start) eq) s
      (index (slots p d))
  saturated {F = F} w p (action {A} {b} {x} a m y) t h with use-inv h
  ... | mot , seed , arg′ , eq rewrite at (view F) A point | at (view F) A x | binder F A =
    P.feed (P.feed (P.motive (saturated (extend-layout w owner S.same)
             (up p) a universe mot))
           (saturated w p m (plugged {push point local} (pushed star (λ _ → variable′)) a) seed))
           (saturated w p y owner arg′)

  -- The row carries the remaining parameters. Earlier actual arguments
  -- are plugged into each domain before recursively certifying its body.
  consume : ∀ {Γ Δ} {F : Frame V} {L α} → Layout Γ Δ F L → Profile Γ F α →
    ∀ {ρ As as B T X f} → All ρ → Faces As → Faces as → Face B → Face T →
    row (stack F ρ) As B ≈ X → Trail F L as X (code F T) →
    P.Public α (count As) f → P.Public α 0 (feed (view F) f as)
  consume w p h []ᶠ []ᶠ b t e (stop q) r = r
  consume {F = F} w p {ρ} {B = B} h []ᶠ (_ ∷ᶠ _) b t e (step q _ _) r =
    absurd (incompatible F (plugged h b) (via (by-eq (stack-law F ρ B)) (via e q)))
  consume {F = F} w p h (_ ∷ᶠ _) []ᶠ b t e (stop q) r =
    absurd (incompatible F t (back (via e q)))
  consume {F = F} w p {ρ} {A ∷ As} {a ∷ as} {B} h (d ∷ᶠ ds) (u ∷ᶠ us) b t e
    (step q x rest) r with split (via e q)
  ... | dom , cod = consume w p {ρ = push a ρ} (pushed u h) ds us b t
      (via (by-eq (sym (stack-step F ρ a As B))) (S.move (C.one (code F a)) cod)) rest
      (P.feed r (saturated w p u (plugged h d)
        (change x (back (via (by-eq (stack-law F ρ A)) dom)))))

-- The images preserve arities. The sample itself need not be injective,
-- and its resulting public spelling is a syntactic assertion, independent
-- of whether it has also been checked in a particular target telescope.
sample : ∀ {Γ Δ} {F : Frame V} {L α δ e A t} {σ : Sub V W} →
         Layout Γ Δ F L → Profile Γ F α → Face e → Face A →
         Has L (code F e) (code F A) → t ≈ code F e → P.Fixed α δ σ →
         Σ _ λ u → P.Public δ 0 u × (subst σ t ≈ u)
sample {F = F} {e = e} {σ = σ} w p f a d q s =
  subst σ (code F e) , P.forward s (saturated w p f a d) , S.move σ q

present : ∀ {Γ Δ} {F : Frame V} {G : Frame W} {L α δ e A t} {σ : Sub V W} →
          Layout Γ Δ F L → Profile Γ F α → Face e → Face A →
          Has L (code F e) (code F A) → t ≈ code F e → P.Fixed α δ σ → Total G δ →
          Σ Expr λ b → Face b × (subst σ t ≈ code G b)
present w p f a d q s h with sample w p f a d q s
... | u , g , r with spine h g empty-stack
...   | b , i , refl = b , i , r

-- The numerical profile is read directly from a signature. Values
-- beyond the last slot do not enter any successful generic typing.
open import LawV2.SelfContainmentGenerativity using (_≤_; _<_; z≤n; s≤s; ≤-refl)
import Wall1.ReflectShape as R

private
  install : Nat → Nat → (Nat → Nat) → Nat → Nat
  install zero v f zero = v
  install zero v f (suc i) = f (suc i)
  install (suc n) v f zero = f zero
  install (suc n) v f (suc i) = install n v (f ∘ suc) i

  installed : ∀ n v f → install n v f n ≡ v
  installed zero v f = refl
  installed (suc n) v f = installed n v (f ∘ suc)

  prior : ∀ {n i} → i < n → ∀ v f → install n v f i ≡ f i
  prior {suc n} {zero} h v f = refl
  prior {suc n} {suc i} (s≤s h) v f = prior h v (f ∘ suc)

  grow : ∀ {i j} → i ≤ j → i ≤ suc j
  grow z≤n = z≤n
  grow (s≤s h) = s≤s (grow h)

  before : ∀ {Γ i d} → Slot Γ i d → i < length Γ
  before last = ≤-refl
  before (old s) = grow (before s)

width : Context → Nat → Nat
width empty _ = 0
width (Γ ▻ decl As B) = install (length Γ) (count As) (width Γ)

private
  measures : ∀ {Γ i As B} → Slot Γ i (decl As B) → width Γ i ≡ count As
  measures (last {Γ} {decl As B}) = installed (length Γ) (count As) (width Γ)
  measures (old {Γ} {e = decl Cs D} s) =
    trans (prior (before s) (count Cs) (width Γ)) (measures s)

standard-profile : ∀ Γ → Profile Γ initial (R.arity (width Γ))
nullary (standard-profile Γ) i = refl
slots (standard-profile Γ) s = measures s

standard-total : ∀ Γ → Total initial (R.arity (width Γ))
standard-total Γ = R.base (width Γ)
