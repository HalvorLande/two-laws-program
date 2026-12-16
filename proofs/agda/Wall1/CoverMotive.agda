{-# OPTIONS --safe --without-K #-}

-- A non-erasing expansion of a binary *family* can repair a partial
-- call in motive position. Even preserving every complete public use
-- does not imply reflection for an arbitrary checked backend term.
module Wall1.CoverMotive where

open import Wall1.ReflectSyntax hiding (same)
open import Wall1.ReflectLayout using (table; standard)
open import Wall1.ReflectFusion using (both; fuse)
open import Wall1.ReflectReadback using (clean; faithful)
open import Wall1.ReflectAssignment using
  (Sat; Exposure; test; visible; source; agree; app-cong)
open import Wall1.ReflectSelector using (Outside)
import Wall1.ReflectFixed as P
import Wall1.ReflectReduction as D
import Wall1.ReflectSubject as H
import Wall1.ReflectSaturation as R
import Wall1.ReflectEta as E
import Wall1.SpecializeDiamond as S
import Wall1.ConsumerSyntax as K
open S using (_≈_; _↠_; same; step; stop)

-- The target copy of slot 0 is an independent parameter. Substitution
-- is simultaneous, so the displayed assignment is not recursive.
F : Expr → Expr → Expr
F x y = meta 0 (x ∷ y ∷ [])

u b z : Expr
u = meta 1 []
b = meta 2 []
z = meta 3 []

domains = unit-type ∷ unit-type ∷ []
family = decl domains (sort 0)
Γ = empty ▻ family ▻ decl [] unit-type ▻ decl [] (F u point) ▻ decl [] unit-type
L = table Γ nil initial

answer : Expr
answer = elim (F u (local 0)) b z

derivation : Der basic Γ nil answer (F u z)
derivation = use (call (old (old (old last)))
  (more (call (old (old last)) done) (more (var here) done)))
  (call (old last) done) (call last done)

-- Public substitution, including the later declaration b : F(u,*).
σ : Images
σ zero = F (local 1) (local 0)
σ (suc i) = meta (suc i) []

assignment : MapTo basic Γ Γ σ
assignment = bodies image-ok
  where
  image-ok : ∀ {i As B} → Slot Γ i (decl As B) →
    Der basic Γ (image σ (params As)) (σ i) (act σ B)
  image-ok last = call last done
  image-ok (old last) = call (old last) done
  image-ok (old (old last)) = call (old (old last)) done
  image-ok (old (old (old last))) = call (old (old (old last)))
    (more (var (there here)) (more (var here) done))
  image-ok (old (old (old (old ()))))

f = k-var (slot 0)
x = k-var (slot 1)
y = k-var (slot 2)
t = k-var (slot 3)
binary = k-pi {Name} k-unit-ty (k-pi k-unit-ty (k-sort 0))

-- An explicit lambda is needed only at the boundary between E and its
-- motive. Stock conversion has no rule inserting one at a neutral head.
original : KTm Name
original = K.use (k-app f x) y t

result = code initial (F u z)
base = code initial (F u point)

strict-F : D.Strict L f binary
strict-F = D.var {A = binary}
  (domains , sort 0 , old (old (old last)) , (owner ∷ᶠ owner ∷ᶠ []ᶠ) , universe , same) same

strict-u : D.Strict L x k-unit-ty
strict-u = D.var {A = k-unit-ty} ([] , unit-type , old (old last) , []ᶠ , owner , same) same

strict-b : D.Strict L y base
strict-b = D.var {A = base} ([] , F u point , old last , []ᶠ ,
  named (named []ᶠ ∷ᶠ star ∷ᶠ []ᶠ) , same) same

strict-z : D.Strict L t k-unit-ty
strict-z = D.var {A = k-unit-ty} ([] , unit-type , last , []ᶠ , owner , same) same

checked : D.Strict L original result
checked = D.app (D.app (D.app (D.global same) (D.app strict-F strict-u same) same)
  strict-b same) strict-z same

normal : S.Normal original
normal (K.ap₁ (K.ap₁ (K.ap₁ ())))
normal (K.ap₁ (K.ap₁ (K.ap₂ (K.ap₁ ()))))
normal (K.ap₁ (K.ap₁ (K.ap₂ (K.ap₂ ()))))
normal (K.ap₁ (K.ap₂ ()))
normal (K.ap₂ ())

outside : ∀ {α} → Outside α original
outside p e with S.unique normal (P.normal p) e
... | refl = bad p
  where
  bad : ∀ {δ} → P.Public δ 0 original → K.Empty
  bad (P.feed (P.feed (P.feed () _) _) _)

-- Exclude all structural compiler images, even before the public
-- derivation or the arity discipline is supplied.
no-body : ∀ {e} → Face e → original ≈ code initial e → K.Empty
no-body a h = outside (R.saturated (standard Γ nil initial) (R.standard-profile Γ)
  a (named (named []ᶠ ∷ᶠ named []ᶠ ∷ᶠ []ᶠ))
  (D.embed (H.expose checked h (clean initial a)))) h

-- The stock-normal body is literally F(a,t), with one occurrence of
-- each independent parameter. Its closure is a checked backend image.
η : KTm Name
η = k-lam k-unit-ty (k-lam k-unit-ty
  (k-app (k-app (k-var (free (free (slot 0)))) (k-var (free bound))) (k-var bound)))

strict-η : D.Strict L η binary
strict-η = D.lam (D.owner same) (D.lam (D.owner same)
  (D.app (D.app (D.wk (D.wk strict-F)) (D.wk (D.var same same)) same)
         (D.var same same) same) same) same

τ : Sub Name Name
τ (slot zero) = η
τ (slot (suc i)) = k-var (slot (suc i))
τ (pos i) = k-var (pos i)

-- Even independently inspecting every fully applied occurrence
-- cannot distinguish τ from the identity.
both-arguments : E.probe 2 η ↠ E.probe 2 f
both-arguments = step (S.app (S.beta (S.stay _) S.var) S.var)
  (step (S.beta (S.stay _) S.var) stop)

comparison : ∀ (g : Nat → KTm Name) → E.probe 2 (g 0) ≈ E.probe 2 f →
  (∀ i → g (suc i) ≡ k-var (slot (suc i))) → Exposure Γ g (view initial) σ
test (comparison g h k) last = S.by-eq (k 2)
test (comparison g h k) (old last) = S.by-eq (k 1)
test (comparison g h k) (old (old last)) = S.by-eq (k 0)
test (comparison g h k) (old (old (old last))) = h
test (comparison g h k) (old (old (old (old ()))))
visible (comparison g h k) last = named []ᶠ
visible (comparison g h k) (old last) = named []ᶠ
visible (comparison g h k) (old (old last)) = named []ᶠ
visible (comparison g h k) (old (old (old last))) = named (variable′ ∷ᶠ variable′ ∷ᶠ []ᶠ)
visible (comparison g h k) (old (old (old (old ()))))

stable : ∀ {e} → Sat Γ e → subst τ (code initial e) ≈ code initial e
stable {e} a = S.via (S.by-eq (fuse {σ = τ} {view initial}
  {source (τ ∘ slot) (view initial)} (both (λ _ → refl) (λ _ → refl)) e))
  (S.via (agree (comparison (τ ∘ slot) (S.forward both-arguments) (λ _ → refl)) a)
    (S.back (agree (comparison (k-var ∘ slot) same (λ _ → refl)) a)))

-- A genuinely typed substitution, transporting b at its dependent type.
typed : D.Typed L L τ
typed {slot i} (As , B , last , _ , _ , p) =
  D.change strict-z (S.move τ (S.back p))
typed {slot i} (As , B , old last , _ , _ , p) =
  D.change strict-b (S.via (S.back (stable {F u point} base-use)) (S.move τ (S.back p)))
  where
  open import Wall1.ReflectAssignment
  base-use : Sat Γ (F u point)
  base-use = slot-ok (old (old (old last))) refl
    (next-ok (slot-ok (old (old last)) refl empty-ok) (next-ok point-ok empty-ok))
typed {slot i} (As , B , old (old last) , _ , _ , p) =
  D.change strict-u (S.move τ (S.back p))
typed {slot i} (As , B , old (old (old last)) , _ , _ , p) =
  D.change strict-η (S.move τ (S.back p))
typed {slot i} (As , B , old (old (old (old ()))) , _ , _ , p)
typed {pos i} (A , () , _ , _)

-- The one exposed application supplies the missing lambda. No β-step
-- discards a parameter, and no computation at E has been used.
repair : subst τ original ↠ code initial answer
repair = step (S.app (S.app (S.app S.glob (S.beta (S.stay _) S.var)) S.var) S.var) stop

answer-use : Sat Γ answer
answer-use = elim-ok
  (slot-ok (old (old (old last))) refl (next-ok u-use (next-ok loc-ok empty-ok)))
  (slot-ok (old last) refl empty-ok) (slot-ok last refl empty-ok)
  where
  open import Wall1.ReflectAssignment
  u-use : Sat Γ u
  u-use = slot-ok (old (old last)) refl empty-ok

result-use : Sat Γ (F u z)
result-use = slot-ok (old (old (old last))) refl
  (next-ok (slot-ok (old (old last)) refl empty-ok)
    (next-ok (slot-ok last refl empty-ok) empty-ok))
  where open import Wall1.ReflectAssignment

reindexed : D.Strict L (subst τ original) (subst τ result)
reindexed = D.reindex {L = L} {M = L} {σ = τ} typed checked

after : D.Strict L (code initial answer) result
after = D.change (H.reduce reindexed repair) (stable result-use)

-- The two different generic answers become equal under τ, even
-- though τ is injective on all saturated public compiler images.
different : original ≈ code initial answer → K.Empty
different = no-body {answer} (action (named (named []ᶠ ∷ᶠ variable′ ∷ᶠ []ᶠ))
  (named []ᶠ) (named []ᶠ))

identified : subst τ original ≈ subst τ (code initial answer)
identified = S.via (S.forward repair) (S.back (stable answer-use))

injective : ∀ {e a} → Sat Γ e → Sat Γ a →
  subst τ (code initial e) ≈ subst τ (code initial a) → e ≡ a
injective p q h = faithful initial (surface′ p) (surface′ q)
  (S.via (S.back (stable p)) (S.via h (stable q)))
  where
  open import Wall1.ReflectAssignment
  mutual
    surface′ : ∀ {e} → Sat Γ e → Face e
    surface′ sort-ok = universe
    surface′ loc-ok = variable′
    surface′ unit-ok = owner
    surface′ point-ok = star
    surface′ (slot-ok s k u) = named (surface* u)
    surface′ (elim-ok a b t) = action (surface′ a) (surface′ b) (surface′ t)

    surface* : ∀ {as} → AllSat Γ as → Faces as
    surface* empty-ok = []ᶠ
    surface* (next-ok a as) = surface′ a ∷ᶠ surface* as

-- The example generalizes to any public body. For this signature,
-- choose any allowed endosubstitution. Every public two-binder
-- replacement for F turns the hidden answer into a public shape.
import Wall1.CoverForward as W
import Wall1.ReflectShape as Shape
import Wall1.ReflectTyping as Typing
import Wall1.CompositionSyntax as C
import LawV2.GenericSubstitutionNaturality as G
open import Wall1.ReflectBackend using (_×_; split)

α = Shape.arity (R.width Γ)

allowed : W.Allowed α τ
allowed (slot zero) = W.replace refl
  (P.feed (P.feed (P.name _) (P.name _)) (P.name _))
allowed (slot (suc i)) = W.keep
allowed (pos i) = W.keep

-- A body in two open variables becomes a public motive after one
-- application. Its domain annotation must be Unit to give a literal
-- public motive. Strict typing suffices for convertible annotations.
module AnyBody {ρ : Sub Name Name} {A B} (a : W.Allowed α ρ)
  (p : P.Public (P.extend (P.extend α)) 0 B)
  (explicit : ρ (slot zero) ≈ k-lam A (k-lam k-unit-ty B)) where

  exposes : W.Presented α (subst ρ original)
  exposes with W.forward a (P.name (slot 1)) | W.forward a (P.name (slot 2))
             | W.forward a (P.name (slot 3))
  ... | i , h , e | j , k , r | l , m , s =
    _ , P.feed (P.feed (P.motive (W.partial h p)) k) m ,
    app-cong (app-cong (app-cong same head-law) r) s
    where
    head-law : k-app (ρ (slot zero)) (ρ (slot 1)) ≈
      k-lam k-unit-ty (subst (lift-sub (C.one i)) B)
    head-law = S.via (app-cong explicit e)
      (S.forward (step (S.beta (S.stay _) (S.stay i)) stop))

  -- When the substitution checks, the observed term has a public
  -- derivation at the reconstructed dependent result.
  typed-answer : D.Typed L L ρ →
    Σ Expr (λ e → Σ Expr (λ T → Face e × Face T × Der basic Γ nil e T ×
      (subst ρ original S.↠ code initial e) × (subst ρ result S.↠ code initial T)))
  typed-answer h with exposes | W.forward a (P.feed (P.feed (P.name (slot 0))
      (P.name (slot 1))) (P.name (slot 3)))
  ... | v , q , eq | c , d , eT
      with Shape.spine (R.standard-total Γ) q Shape.empty-stack
         | Shape.spine (R.standard-total Γ) d Shape.empty-stack
  ...   | e , m , refl | T , n , refl = e , T , m , n ,
    Typing.reflect (standard Γ nil initial) m n (D.embed (D.change
      (H.expose (D.reindex {L = L} {M = L} {σ = ρ} h checked) eq (clean initial m)) eT)) ,
    to-normal (clean initial m) eq , to-normal (clean initial n) eT
    where open import Wall1.ForkLift using (to-normal)

-- F is the only positive-arity name in this profile. Among typed
-- allowed substitutions, public shape reflects for all checked terms
-- exactly when F is kept as a neutral name. The necessity argument
-- needs only the single original judgment above.
Reflects : Sub Name Name → Set
Reflects ρ = ∀ {v T} → D.Strict L v T → W.Presented α (subst ρ v) → W.Presented α v

private
  second-domain : ∀ {A B c} → D.Strict L (k-lam A (k-lam B c)) binary → B ≈ k-unit-ty
  second-domain (D.lam _ (D.lam _ _ d) e) with split e
  ... | _ , cod with split (S.via d cod)
  ...   | dom , _ = dom

  force-name : ∀ {ρ : Sub Name Name} {v} → W.Allowed α ρ → D.Typed L L ρ →
    Reflects ρ → W.Choice α (slot 0) v → ρ (slot 0) ≡ v → ρ (slot 0) ≡ f
  force-name a h r W.keep eq = eq
  force-name {ρ} a h r (W.replace {A} {B} {c} _ p) eq = Typing.absurd impossible
    where
    typed-image : D.Strict L (k-lam A (k-lam B c)) binary
    typed-image rewrite sym eq = D.reindex {L = L} {M = L} {σ = ρ} h strict-F

    upgraded : ρ (slot 0) ≈ k-lam A (k-lam k-unit-ty c)
    upgraded = S.via (S.by-eq eq) (S.respect
      (λ q → S.lam (S.stay A) (S.lam q (S.stay c))) (second-domain typed-image))

    impossible : K.Empty
    impossible with r checked (AnyBody.exposes {ρ = ρ} a p upgraded)
    ... | _ , s , k = outside s k

  nullary : ∀ {i v} → α i ≡ 0 → W.Choice α i v → v ≡ k-var i
  nullary q W.keep = refl
  nullary q (W.replace e _) with trans (sym q) e
  ... | ()

  zero-width : ∀ i → α (slot (suc i)) ≡ 0
  zero-width zero = refl
  zero-width (suc zero) = refl
  zero-width (suc (suc zero)) = refl
  zero-width (suc (suc (suc i))) = refl

necessary : ∀ {ρ} → W.Allowed α ρ → D.Typed L L ρ → Reflects ρ → ρ (slot 0) ≡ f
necessary {ρ} a h r = force-name {ρ} a h r (a (slot 0)) refl

sufficient : ∀ {ρ} → W.Allowed α ρ → ρ (slot 0) ≡ f → Reflects ρ
sufficient {ρ} a h {v} d (w , p , q) = w , p , S.via
  (S.by-eq (sym (trans (G.subst-cong {σ₁ = ρ} {G.id-sub} idem v) (G.subst-id v)))) q
  where
  idem : ∀ i → ρ i ≡ k-var i
  idem (slot zero) = h
  idem (slot (suc i)) = nullary (zero-width i) (a (slot (suc i)))
  idem (pos i) = nullary refl (a (pos i))
