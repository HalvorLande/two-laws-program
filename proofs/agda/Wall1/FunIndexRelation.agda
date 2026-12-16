{-# OPTIONS --safe --without-K #-}

module Wall1.FunIndexRelation where

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import LawV2.GenericSubstitutionNaturality
open import Wall1.ReflectFixed using (extend)
open import Wall1.CompositionSyntax using (here; up)
import Wall1.ConsumerSyntax as K
open K using (Step; Steps; use; Empty; Theory; stock; plus-compute)

open import Wall1.FunIndexGuard using (Guard; higher; along; weaken)
open import Wall1.FunIndexBackend using (C; C-map)
import Wall1.CompositionSyntax as D
import Wall1.SpecializeDiamond as S

private variable
  V W : Set
  a b t u : KTm V
  α δ : V → Nat
  n : Nat
  i : Theory

private variable
  Z : Set
  s : Z
  j : Z → V
  k : Z → W

A : V → KTm V
A p = k-app (k-var p) k-unit

-- A head has two closures to open. The index sits beneath the
-- binders that remain. In the full case the two visible arguments
-- are related to the original ones by independent subderivations.
start : V → KTm (Lift (Lift V)) → KTm V
start p z = k-lam (A p) (k-lam (A (free p)) (C (A (free (free p))) z (up here) here))

wait : V → KTm (Lift V) → KTm V → KTm V
wait p z x = k-lam (A p) (C (A (free p)) z (up x) here)

data Rel {Z : Set} (i : Theory) (s : Z) {V : Set} (j : Z → V) :
         KTm V → KTm V → Set where
  var : ∀ x → Rel i s j (k-var x) (k-var x)
  star : Rel i s j k-unit k-unit
  unit : Rel i s j k-unit-ty k-unit-ty
  level : ∀ n → Rel i s j (k-sort n) (k-sort n)
  global : ∀ n → Rel i s j (k-global n) (k-global n)
  app : ∀ {f g a b} → Rel i s j f g → Rel i s j a b → Rel i s j (k-app f a) (k-app g b)
  pi : ∀ {A B a b} → Rel i s j A B → Rel i s (higher j) a b →
       Rel i s j (k-pi A a) (k-pi B b)
  lam : ∀ {A B a b} → Rel i s j A B → Rel i s (higher j) a b →
       Rel i s j (k-lam A a) (k-lam B b)
  sigma : ∀ {A B a b} → Rel i s j A B → Rel i s (higher j) a b →
       Rel i s j (k-sigma A a) (k-sigma B b)
  pair : ∀ {A B a b u v} → Rel i s j A B → Rel i s j a b → Rel i s j u v →
         Rel i s j (k-pair A a u) (k-pair B b v)
  fst : ∀ {a b} → Rel i s j a b → Rel i s j (k-fst a) (k-fst b)
  snd : ∀ {a b} → Rel i s j a b → Rel i s j (k-snd a) (k-snd b)
  head : ∀ {p z} → Guard i (higher (higher j)) z →
         Rel i s j (k-var (j s)) (start (j p) z)
  half : ∀ {p z x u} → Guard i (higher j) z → Rel i s j x u →
         Rel i s j (k-app (k-var (j s)) x) (wait (j p) z u)
  full : ∀ {p z x u y v} → Guard i j z → Rel i s j x u → Rel i s j y v →
         Rel i s j (k-app (k-app (k-var (j s)) x) y) (C (A (j p)) z u v)

ren : ∀ (r : V → W) → (∀ x → r (j x) ≡ k x) →
      Rel i s j a b → Rel i s k (rename r a) (rename r b)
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
ren {s = s} r h (head {p} {z} g) rewrite h s | h p = head {p = p}
  (weaken {a = z} (lift-ren (lift-ren r)) (λ x → cong free (cong free (h x))) g)
ren {s = s} r h (half {p} {z} {u = u} g t) rewrite h s | h p | rename-comp (lift-ren r) free u
  | sym (rename-comp free r u) = half {p = p}
    (weaken {a = z} (lift-ren r) (λ x → cong free (h x)) g) (ren r h t)
ren {s = s} r h (full {p} {z} g t u) rewrite h s | h p = full {p = p} (weaken {a = z} r h g) (ren r h t) (ren r h u)

record SubRel {Z V W : Set} (i : Theory) (s : Z) (j : Z → V) (k : Z → W)
              (σ τ : Sub V W) : Set where
  constructor maps
  field
    fix : ∀ x → σ (j x) ≡ k-var (k x)
    fix′ : ∀ x → τ (j x) ≡ k-var (k x)
    point : ∀ x → Rel i s k (σ x) (τ x)
open SubRel

lift : ∀ {σ τ} → SubRel i s j k σ τ → SubRel i s (higher j) (higher k) (lift-sub σ) (lift-sub τ)
fix (lift h) x = cong up (fix h x)
fix′ (lift h) x = cong up (fix′ h x)
point (lift h) bound = var _
point (lift h) (free x) = ren free (λ _ → refl) (point h x)

plug : ∀ {σ τ} → SubRel i s j k σ τ → Rel i s j a b → Rel i s k (subst σ a) (subst τ b)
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
plug {s = s} {τ = τ} h (head {p} {z} g) rewrite fix h s | fix′ h p = head {p = p}
  (along {a = z} (lift-sub (lift-sub τ)) (fix′ (lift (lift h))) g)
plug {s = s} {τ = τ} h (half {p} {z} {u = u} g t) rewrite fix h s | fix′ h p | D.under τ u =
  half {p = p} (along {a = z} (lift-sub τ) (fix′ (lift h)) g) (plug h t)
plug {s = s} {τ = τ} h (full {p} {z} g t u) rewrite fix h s | fix′ h p =
  full {p = p} (along {a = z} τ (fix′ h) g) (plug h t) (plug h u)

cut : ∀ {t u} → Rel i s (higher j) t u → Rel i s j a b →
      Rel i s j (subst (K.one a) t) (subst (K.one b) u)
cut p q = plug (maps (λ _ → refl) (λ _ → refl) (λ { bound → q ; (free x) → var x })) p
