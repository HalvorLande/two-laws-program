{-# OPTIONS --safe --without-K #-}

-- From stock typing of an exposed public expression at a public type
-- to an actual derivation. In particular we do not assume a source
-- typing derivation for any of its argument expressions.
module Wall1.ReflectTyping where

open import Wall1.ReflectSyntax hiding (back)
open import Wall1.ReflectBackend
open import Wall1.ReflectLayout
open import Wall1.ReflectFusion using (local-law; cut-row; at; binder)
open import Wall1.ReflectReadback
import Wall1.CompositionSyntax as C
import Wall1.ConsumerSyntax as K
import Wall1.ConsumerReplay as Replay
import Wall1.ReturnSyntax as R
import Wall1.SpecializeDiamond as S
open S using (_≈_; via; by-eq; back)

private variable V : Set

absurd : {X : Set} → K.Empty → X
absurd ()

not-neutral : ∀ {A : KTm V} {B} → Neutral (k-pi A B) → K.Empty
not-neutral ()

not-product : ∀ (F : Frame V) {e} → Face e → Product (code F e) → K.Empty
not-product F universe (product _ _ ())
not-product F variable′ (product _ _ ())
not-product F (named {i} as) (product A B h) =
  conflict (neutral F as (name {x = global F i})) h
  where
  conflict : ∀ {t : KTm _} → Neutral t → t ≡ k-pi A B → K.Empty
  conflict n refl = not-neutral n
not-product F owner (product _ _ ())
not-product F star (product _ _ ())
not-product F (action _ _ _) (product _ _ ())

incompatible : ∀ (F : Frame V) {e A B} → Face e → code F e ≈ k-pi A B → K.Empty
incompatible F h (S.meet t p q) with parts q
... | product A B eq , _ = not-product F h
  (product A B (trans (Replay.stays (clean F h) (S.to-stock p)) eq))

-- Trail stores only backend typing and conversion for the spine.
-- No successful public arity check has been assumed.
data Trail {V : Set} (F : Frame V) (L : Lookup V) :
     List Expr → KTm V → KTm V → Set where
  stop : ∀ {T U} → T ≈ U → Trail F L [] T U
  step : ∀ {a as T U A B} → T ≈ k-pi A B → Has L (code F a) A →
         Trail F L as (C.cut (code F a) B) U → Trail F L (a ∷ as) T U

peel : ∀ (F : Frame V) {L f T} as → Has L (feed (view F) f as) T →
  Σ _ (λ A → Has L f A × Trail F L as A T)
peel F [] h = _ , h , stop S.same
peel F (a ∷ as) h with peel F as h
... | _ , app f x p , rest = _ , f , step S.same x (prepend p rest)
  where
  prepend : ∀ {V} {F : Frame V} {L as A B T} → A ≈ B → Trail F L as B T → Trail F L as A T
  prepend v (stop e) = stop (via v e)
  prepend v (step e d k) = step (via v e) d k
... | _ , other () , _

-- δ accumulates arguments in the order the backend consumes them.
stack : Frame V → Images → Env V
stack F ρ = env (head (view F)) (code F ∘ ρ)

stack-law : (F : Frame V) → ∀ ρ A → code F (plug ρ A) ≡ emit (stack F ρ) A
stack-law F ρ = local-law (view F) (stack F ρ) ρ (λ _ → refl) (λ _ → refl)

stack-step : (F : Frame V) → ∀ ρ a As B →
  C.cut (code F a) (row (bind (stack F ρ)) As B) ≡ row (stack F (push a ρ)) As B
stack-step F ρ a As B = trans (cut-row (stack F ρ) (code F a) As B)
  (equal (enter (stack F ρ) (code F a)) (stack F (push a ρ)) As B
    (λ _ → refl) (λ { zero → refl ; (suc _) → refl }))
  where
  equal : ∀ {V} (g d : Env V) As B → (∀ i → head g i ≡ head d i) →
          (∀ i → arg g i ≡ arg d i) → row g As B ≡ row d As B
  equal g d [] B h u = Wall1.ReflectFusion.ext h u B
  equal g d (A ∷ As) B h u = cong₂ k-pi (Wall1.ReflectFusion.ext h u A)
    (equal (bind g) (bind d) As B (λ i → cong C.up (h i))
      (λ { zero → refl ; (suc i) → cong C.up (u i) }))

finish : ∀ {Γ Δ e A B} (F : Frame V) → Face A → Face B →
  code F A ≈ code F B → Der basic Γ Δ e A → Der basic Γ Δ e B
finish F a b h d rewrite faithful F a b h = d

mutual
  reflect : ∀ {Γ Δ} {F : Frame V} {L e A} → Layout Γ Δ F L → Face e → Face A →
    Has L (code F e) (code F A) → Der basic Γ Δ e A
  reflect {F = F} w universe t (sort-of h) = finish F universe t h (level _)
  reflect {F = F} w owner t (owner-of h) = finish F universe t h unit
  reflect {F = F} w star t (point-of h) = finish F owner t h intro
  reflect {F = F} w (variable′ {i}) t (ref v h) with positions w i _ v
  ... | A , x , a , p = finish F a t (via (back p) h) (var x)
  reflect {F = F} w (named {i} {as} u) t h
    with peel F {f = k-var (global F i)} as h
  ... | _ , ref v eq , s with globals w i _ v
  ...   | As , B , decl-proof , ds , b , p with check-list w {ρ = pad}
          (λ _ → star) ds u b t (via (back p) eq) s
  ...     | args , refl = call decl-proof args
  reflect {F = F} w (action {A} {b} {x} a m y) t h with use-inv h
  ... | mot , seed , index , eq rewrite at (view F) A point | at (view F) A x | binder F A =
    finish F (plugged {push x local} (pushed y (λ _ → variable′)) a) t eq
      (use (reflect (extend-layout w owner S.same) a universe mot)
           (reflect w m (plugged {push point local} (pushed star (λ _ → variable′)) a) seed)
           (reflect w y owner index))
  reflect w universe t (other ())
  reflect w variable′ t (other ())
  reflect w owner t (other ())
  reflect w star t (other ())

  check-list : ∀ {Γ Δ} {F : Frame V} {L} → Layout Γ Δ F L →
    ∀ {ρ As as B T X} → All ρ → Faces As → Faces as → Face B → Face T →
    row (stack F ρ) As B ≈ X → Trail F L as X (code F T) →
    Args basic Γ Δ ρ As as × (plug (load ρ as) B ≡ T)
  check-list {F = F} w {ρ} {B = B} h []ᶠ []ᶠ b t e (stop q) =
    done , faithful F (plugged h b) t (via (by-eq (stack-law F ρ B)) (via e q))
  check-list {F = F} w {ρ} {B = B} h []ᶠ (_ ∷ᶠ _) b t e (step q _ _) =
    absurd (incompatible F (plugged h b) (via (by-eq (stack-law F ρ B)) (via e q)))
  check-list {F = F} w h (_ ∷ᶠ _) []ᶠ b t e (stop q) =
    absurd (incompatible F t (back (via e q)))
  check-list {F = F} w {ρ} {A ∷ As} {a ∷ as} {B} h (d ∷ᶠ ds) (u ∷ᶠ us) b t e
    (step q x rest) with split (via e q)
  ... | dom , cod with check-list w {ρ = push a ρ} (pushed u h) ds us b t
          (via (by-eq (sym (stack-step F ρ a As B))) (S.move (C.one (code F a)) cod)) rest
  ...   | tail-proof , eq = more
    (reflect w u (plugged h d) (change x (back (via (by-eq (stack-law F ρ A)) dom))))
    tail-proof , eq
