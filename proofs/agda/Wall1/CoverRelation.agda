{-# OPTIONS --safe --without-K #-}

module Wall1.CoverRelation where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import LawV2.GenericSubstitutionNaturality
open import Wall1.ReflectFixed using (Public; extend)
open import Wall1.ReflectBackend using (_×_)
import Wall1.ReflectFixed as P
import Wall1.CompositionSyntax as C
import Wall1.ConsumerSyntax as K
import Wall1.SpecializeDiamond as S

open import Wall1.CoverBody
open C using (here; up)
private variable
  V W Z : Set
  α : Z → Nat
  M : Z → Set
  i : Z → V
  j : Z → W
  a b : KTm V

-- Permanent names are carried by i. Ordinary beta can substitute for
-- a local, never for the selector or the free names of its template.
higher : (Z → V) → Z → Lift V
higher i = free ∘ i

start : (Z → V) → KTm (Lift (Lift Z)) → KTm (Lift (Lift V))
start i T = fill (higher (higher i)) T (up here) here

wait : (Z → V) → KTm (Lift (Lift Z)) → KTm V → KTm (Lift V)
wait i T u = fill (higher i) T (up u) here

-- Relate the open computation and a development of its instance.
-- Only the three states of a replaced binary name need extra rules.
data Rel {Z : Set} (α : Z → Nat) (M : Z → Set) {V : Set} (i : Z → V) :
         KTm V → KTm V → Set where
  var : ∀ x → Rel α M i (k-var x) (k-var x)
  star : Rel α M i k-unit k-unit
  unit : Rel α M i k-unit-ty k-unit-ty
  level : ∀ n → Rel α M i (k-sort n) (k-sort n)
  global : ∀ n → Rel α M i (k-global n) (k-global n)
  app : ∀ {f g a b} → Rel α M i f g → Rel α M i a b → Rel α M i (k-app f a) (k-app g b)
  pi : ∀ {A B a b} → Rel α M i A B → Rel α M (higher i) a b →
       Rel α M i (k-pi A a) (k-pi B b)
  lam : ∀ {A B a b} → Rel α M i A B → Rel α M (higher i) a b →
       Rel α M i (k-lam A a) (k-lam B b)
  sigma : ∀ {A B a b} → Rel α M i A B → Rel α M (higher i) a b →
       Rel α M i (k-sigma A a) (k-sigma B b)
  pair : ∀ {A B a b u v} → Rel α M i A B → Rel α M i a b → Rel α M i u v →
         Rel α M i (k-pair A a u) (k-pair B b v)
  fst : ∀ {a b} → Rel α M i a b → Rel α M i (k-fst a) (k-fst b)
  snd : ∀ {a b} → Rel α M i a b → Rel α M i (k-snd a) (k-snd b)
  head : ∀ {x T A B} → M x → α x ≡ 2 → Both α T →
         Rel α M i (k-var (i x)) (k-lam A (k-lam B (start i T)))
  half : ∀ {x T B a u} → M x → α x ≡ 2 → Both α T → Rel α M i a u →
         Rel α M i (k-app (k-var (i x)) a) (k-lam B (wait i T u))
  full : ∀ {x T a u b v} → M x → α x ≡ 2 → Both α T → Rel α M i a u → Rel α M i b v →
         Rel α M i (k-app (k-app (k-var (i x)) a) b) (fill i T u v)

-- Distribute weakening and cuts through all three states.
rename-fill : ∀ {i : Z → V} {j : Z → W} (r : V → W) → (∀ x → r (i x) ≡ j x) →
              ∀ T a b → rename r (fill i T a b) ≡ fill j T (rename r a) (rename r b)
rename-fill {i = i} {j} r h T a b = trans (rename-subst-fusion r (slots i a b) T)
  (subst-cong (λ { bound → refl ; (free bound) → refl ; (free (free x)) → cong k-var (h x) }) T)

subst-fill : ∀ {i : Z → V} {j : Z → W} (σ : Sub V W) → (∀ x → σ (i x) ≡ k-var (j x)) →
             ∀ T a b → subst σ (fill i T a b) ≡ fill j T (subst σ a) (subst σ b)
subst-fill {i = i} {j} σ h T a b = trans (subst-comp σ (slots i a b) T)
  (subst-cong (λ { bound → refl ; (free bound) → refl ; (free (free x)) → h x }) T)

up-agree : ∀ {i : Z → V} {j : Z → W} {σ : Sub V W} → (∀ x → σ (i x) ≡ k-var (j x)) →
           ∀ x → lift-sub σ (higher i x) ≡ k-var (higher j x)
up-agree h x = cong up (h x)

first-cut : ∀ (i : Z → V) T u → subst (lift-sub (C.one u)) (start i T) ≡ wait i T u
first-cut i T u = subst-fill {i = higher (higher i)} {higher i} (lift-sub (C.one u))
  (λ _ → refl) T (up here) here

second-cut : ∀ (i : Z → V) T u v → C.cut v (wait i T u) ≡ fill i T u v
second-cut i T u v = trans (subst-fill {i = higher i} {i} (C.one v) (λ _ → refl) T (up u) here)
  (cong (λ a → fill i T a v) (C.drop v u))

ren : ∀ {i : Z → V} {j : Z → W} {a b} (r : V → W) → (∀ x → r (i x) ≡ j x) →
      Rel α M i a b → Rel α M j (rename r a) (rename r b)
ren r h (var x) = var _
ren r h star = star
ren r h unit = unit
ren r h (level n) = level _
ren r h (global n) = global _
ren r h (app p q) = app (ren r h p) (ren r h q)
ren r h (pi p q) = pi (ren r h p) (ren (lift-ren r) (λ x → cong free (h x)) q)
ren r h (lam p q) = lam (ren r h p) (ren (lift-ren r) (λ x → cong free (h x)) q)
ren r h (sigma p q) = sigma (ren r h p) (ren (lift-ren r) (λ x → cong free (h x)) q)
ren r h (pair p q t) = pair (ren r h p) (ren r h q) (ren r h t)
ren r h (fst p) = fst (ren r h p)
ren r h (snd p) = snd (ren r h p)
ren {i = i} {j} r h (head {x} {T} m e p)
  rewrite h x | rename-fill {i = higher (higher i)} {higher (higher j)} (lift-ren (lift-ren r))
    (λ z → cong free (cong free (h z))) T (up here) here = head m e p
ren {i = i} {j} r h (half {x} {T} {u = u} m e p q)
  rewrite h x | rename-fill {i = higher i} {higher j} (lift-ren r)
    (λ z → cong free (h z)) T (up u) here | rename-comp (lift-ren r) free u
    | sym (rename-comp free r u) = half m e p (ren r h q)
ren {i = i} {j} r h (full {x} {T} {u = u} {v = v} m e p q t)
  rewrite h x | rename-fill {i = i} {j} r h T u v = full m e p (ren r h q) (ren r h t)

record SubRel {Z V W : Set} (α : Z → Nat) (M : Z → Set) (i : Z → V) (j : Z → W)
              (σ τ : Sub V W) : Set where
  constructor maps
  field
    fix : ∀ x → σ (i x) ≡ k-var (j x)
    fix′ : ∀ x → τ (i x) ≡ k-var (j x)
    point : ∀ x → Rel α M j (σ x) (τ x)
open SubRel

lift : ∀ {σ τ} → SubRel α M i j σ τ → SubRel α M (higher i) (higher j) (lift-sub σ) (lift-sub τ)
fix (lift h) x = cong up (fix h x)
fix′ (lift h) x = cong up (fix′ h x)
point (lift h) bound = var _
point (lift h) (free x) = ren free (λ _ → refl) (point h x)

plug : ∀ {σ τ} → SubRel α M i j σ τ → Rel α M i a b → Rel α M j (subst σ a) (subst τ b)
plug h (var x) = point h x
plug h star = star
plug h unit = unit
plug h (level n) = level _
plug h (global n) = global _
plug h (app p q) = app (plug h p) (plug h q)
plug h (pi p q) = pi (plug h p) (plug (lift h) q)
plug h (lam p q) = lam (plug h p) (plug (lift h) q)
plug h (sigma p q) = sigma (plug h p) (plug (lift h) q)
plug h (pair p q t) = pair (plug h p) (plug h q) (plug h t)
plug h (fst p) = fst (plug h p)
plug h (snd p) = snd (plug h p)
plug {i = i} {j = j} {τ = τ} h (head {x} {T} m e p)
  rewrite fix h x | subst-fill {i = higher (higher i)} {higher (higher j)} (lift-sub (lift-sub τ))
    (fix′ (lift (lift h))) T (up here) here = head m e p
plug {i = i} {j = j} {τ = τ} h (half {x} {T} {u = u} m e p q)
  rewrite fix h x | subst-fill {i = higher i} {higher j} (lift-sub τ)
    (fix′ (lift h)) T (up u) here | C.under τ u = half m e p (plug h q)
plug {i = i} {j = j} {τ = τ} h (full {x} {T} {u = u} {v = v} m e p q t)
  rewrite fix h x | subst-fill {i = i} {j} τ (fix′ h) T u v = full m e p (plug h q) (plug h t)

cut : ∀ {t u} → Rel α M (higher i) t u → Rel α M i a b → Rel α M i (C.cut a t) (C.cut b u)
cut p q = plug (maps (λ _ → refl) (λ _ → refl) (λ { bound → q ; (free x) → var x })) p
