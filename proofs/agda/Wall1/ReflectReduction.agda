{-# OPTIONS --safe --without-K #-}

-- A stricter stock typing judgment for the reference syntax, with
-- ordinary dependent functions and pairs. Only global 0 (E) is present.
-- Lookup is supplied externally. No well-formedness of the lookup
-- table is needed for substitution or subject reduction.
module Wall1.ReflectReduction where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import LawV2.GenericSubstitutionNaturality
import Wall1.CompositionSyntax as C
import Wall1.SpecializeDiamond as S
import Wall1.ReflectBackend as R
open S using (_≈_; via; same; by-eq; back)
open R using (Lookup; add; signature; _×_)

private variable
  V W : Set
  Z : Set

maximum : Nat → Nat → Nat
maximum zero j = j
maximum (suc i) zero = suc i
maximum (suc i) (suc j) = suc (maximum i j)

-- The conversion at the conclusion of each rule is stock conversion.
-- Sorts are stratified. Domain and pair annotations have to typecheck.
-- There is no catch-all case for irrelevant heads.
data Strict {V : Set} (L : Lookup V) : KTm V → KTm V → Set where
  type : ∀ {i T} → k-sort (suc i) ≈ T → Strict L (k-sort i) T
  var : ∀ {x A T} → L x A → A ≈ T → Strict L (k-var x) T
  owner : ∀ {T} → k-sort 0 ≈ T → Strict L k-unit-ty T
  point : ∀ {T} → k-unit-ty ≈ T → Strict L k-unit T
  global : ∀ {T} → signature ≈ T → Strict L (k-global 0) T
  pi : ∀ {A B i j T} → Strict L A (k-sort i) → Strict (add L A) B (k-sort j) →
       k-sort (maximum i j) ≈ T → Strict L (k-pi A B) T
  lam : ∀ {A b B i T} → Strict L A (k-sort i) → Strict (add L A) b B →
        k-pi A B ≈ T → Strict L (k-lam A b) T
  app : ∀ {f a A B T} → Strict L f (k-pi A B) → Strict L a A →
        C.cut a B ≈ T → Strict L (k-app f a) T
  sig : ∀ {A B i j T} → Strict L A (k-sort i) → Strict (add L A) B (k-sort j) →
        k-sort (maximum i j) ≈ T → Strict L (k-sigma A B) T
  pair : ∀ {D a b A B i T} → Strict L D (k-sort i) → D ≈ k-sigma A B →
         Strict L a A → Strict L b (C.cut a B) →
         k-sigma A B ≈ T → Strict L (k-pair D a b) T
  first : ∀ {p A B T} → Strict L p (k-sigma A B) → A ≈ T → Strict L (k-fst p) T
  second : ∀ {p A B T} → Strict L p (k-sigma A B) →
           C.cut (k-fst p) B ≈ T → Strict L (k-snd p) T

embed : ∀ {L : Lookup V} {t A} → Strict L t A → R.Has L t A
embed (type h) = R.sort-of h
embed (var v h) = R.ref v h
embed (owner h) = R.owner-of h
embed (point h) = R.point-of h
embed (global h) = R.global-E h
embed (pi _ _ _) = R.other R.pi
embed (lam _ b h) = R.fn (embed b) h
embed (app f a h) = R.app (embed f) (embed a) h
embed (sig _ _ _) = R.other R.sigma
embed (pair _ _ _ _ _) = R.other R.pair
embed (first _ _) = R.other R.fst
embed (second _ _) = R.other R.snd

change : ∀ {L : Lookup V} {t A B} → Strict L t A → A ≈ B → Strict L t B
change (type h) p = type (via h p)
change (var v h) p = var v (via h p)
change (owner h) p = owner (via h p)
change (point h) p = point (via h p)
change (global h) p = global (via h p)
change (pi a b h) p = pi a b (via h p)
change (lam a b h) p = lam a b (via h p)
change (app f a h) p = app f a (via h p)
change (sig a b h) p = sig a b (via h p)
change (pair d e a b h) p = pair d e a b (via h p)
change (first t h) p = first t (via h p)
change (second t h) p = second t (via h p)

-- Renaming is proved first, so weakening under a fresh domain is
-- available when lifting an arbitrary simultaneous substitution.
Names : Lookup V → Lookup W → (V → W) → Set
Names L M ρ = ∀ {x T} → L x T → Σ _ (λ D → M (ρ x) D × (D ≈ rename ρ T))

private
  above : (ρ : V → W) (T : KTm V) →
          C.up (rename ρ T) ≡ rename (lift-ren ρ) (C.up T)
  above ρ T = trans (rename-comp free ρ T) (sym (rename-comp (lift-ren ρ) free T))

  ren-eq : (ρ : V → W) {A B : KTm V} → A ≈ B → rename ρ A ≈ rename ρ B
  ren-eq ρ = S.respect (S.ren ρ)

  names-up : ∀ {L : Lookup V} {M : Lookup W} {ρ A} →
             Names L M ρ → Names (add L A) (add M (rename ρ A)) (lift-ren ρ)
  names-up {ρ = ρ} {A} h {bound} p =
    _ , same , via (by-eq (above ρ A)) (ren-eq (lift-ren ρ) p)
  names-up {ρ = ρ} h {free x} (B , v , p) with h v
  ... | D , w , q = _ , (D , w , ren-eq free q) ,
    via (by-eq (above ρ B)) (ren-eq (lift-ren ρ) p)

ren : ∀ {L : Lookup V} {M : Lookup W} {ρ t T} →
      Names L M ρ → Strict L t T → Strict M (rename ρ t) (rename ρ T)
ren {ρ = ρ} h (type p) = type (ren-eq ρ p)
ren {ρ = ρ} h (var v p) with h v
... | _ , w , q = var w (via q (ren-eq ρ p))
ren {ρ = ρ} h (owner p) = owner (ren-eq ρ p)
ren {ρ = ρ} h (point p) = point (ren-eq ρ p)
ren {ρ = ρ} h (global p) = global (ren-eq ρ p)
ren {ρ = ρ} h (pi a b p) = pi (ren h a) (ren (names-up h) b) (ren-eq ρ p)
ren {ρ = ρ} h (lam a b p) = lam (ren h a) (ren (names-up h) b) (ren-eq ρ p)
ren {ρ = ρ} h (app {a = a} {B = B} f u p) =
  app (ren h f) (ren h u) (via (by-eq (sym (C.cut-rename ρ a B))) (ren-eq ρ p))
ren {ρ = ρ} h (sig a b p) = sig (ren h a) (ren (names-up h) b) (ren-eq ρ p)
ren {ρ = ρ} h (pair {a = a} {B = B} d e u v p) = pair (ren h d) (ren-eq ρ e)
  (ren h u) (change (ren h v) (by-eq (C.cut-rename ρ a B))) (ren-eq ρ p)
ren {ρ = ρ} h (first t p) = first (ren h t) (ren-eq ρ p)
ren {ρ = ρ} h (second {p = t} {B = B} u p) =
  second (ren h u) (via (by-eq (sym (C.cut-rename ρ (k-fst t) B))) (ren-eq ρ p))

wk : ∀ {L : Lookup V} {B t A} → Strict L t A → Strict (add L B) (C.up t) (C.up A)
wk p = ren {ρ = free} (λ v → _ , (_ , v , same) , same) p

-- A domain may itself reduce while the term under its binder is
-- being checked. Change the lookup in place without changing names.
context : ∀ {L : Lookup V} {A B b T} → A ≈ B →
          Strict (add L A) b T → Strict (add L B) b T
context {L = L} {A} {B} {b} {T} e h with ren re h
  where
  re : Names (add L A) (add L B) id
  re {bound} {T} p = T , via (ren-eq free (back e)) p , by-eq (sym (rename-id T))
  re {free _} {T} p = T , p , by-eq (sym (rename-id T))
... | d rewrite rename-id b | rename-id T = d

Typed : Lookup V → Lookup W → Sub V W → Set
Typed L M σ = ∀ {x A} → L x A → Strict M (σ x) (subst σ A)

lift : ∀ {L : Lookup V} {M : Lookup W} {σ A} → Typed L M σ →
       Typed (add L A) (add M (subst σ A)) (lift-sub σ)
lift {σ = σ} {A} h {bound} p =
  var same (via (by-eq (sym (C.under σ A))) (S.move (lift-sub σ) p))
lift {σ = σ} h {free x} (B , v , p) =
  change (wk (h v)) (via (by-eq (sym (C.under σ B))) (S.move (lift-sub σ) p))

reindex : ∀ {L : Lookup V} {M : Lookup W} {σ t T} →
          Typed L M σ → Strict L t T → Strict M (subst σ t) (subst σ T)
reindex {σ = σ} h (type p) = type (S.move σ p)
reindex {σ = σ} h (var v p) = change (h v) (S.move σ p)
reindex {σ = σ} h (owner p) = owner (S.move σ p)
reindex {σ = σ} h (point p) = point (S.move σ p)
reindex {σ = σ} h (global p) = global (S.move σ p)
reindex {σ = σ} h (pi a b p) = pi (reindex h a) (reindex (lift h) b) (S.move σ p)
reindex {σ = σ} h (lam a b p) = lam (reindex h a) (reindex (lift h) b) (S.move σ p)
reindex {σ = σ} h (app {a = a} {B = B} f u p) =
  app (reindex h f) (reindex h u)
    (via (by-eq (sym (C.cut-subst σ a B))) (S.move σ p))
reindex {σ = σ} h (sig a b p) = sig (reindex h a) (reindex (lift h) b) (S.move σ p)
reindex {σ = σ} h (pair {a = a} {B = B} d e u v p) =
  pair (reindex h d) (S.move σ e) (reindex h u)
    (change (reindex h v) (by-eq (C.cut-subst σ a B))) (S.move σ p)
reindex {σ = σ} h (first t p) = first (reindex h t) (S.move σ p)
reindex {σ = σ} h (second {p = t} {B = B} u p) =
  second (reindex h u)
    (via (by-eq (sym (C.cut-subst σ (k-fst t) B))) (S.move σ p))

one : ∀ {L : Lookup V} {a A} → Strict L a A → Typed (add L A) L (C.one a)
one {a = a} {A} d {bound} p = change d (via (by-eq (sym (C.drop a A))) (S.move (C.one a) p))
one {a = a} d {free x} (B , v , p) = var v (via (by-eq (sym (C.drop a B))) (S.move (C.one a) p))

cut : ∀ {L : Lookup V} {A b B a} → Strict (add L A) b B → Strict L a A →
      Strict L (C.cut a b) (C.cut a B)
cut b a = reindex (one a) b

identity : ∀ {L : Lookup V} → Typed L L id-sub
identity {L = L} {A = A} v = var v (by-eq (sym (subst-id A)))

compose : ∀ {L : Lookup V} {M : Lookup W} {N : Lookup Z} {σ τ} →
          Typed M N τ → Typed L M σ → Typed L N (τ ∘s σ)
compose {σ = σ} {τ} u v {A = A} h =
  change (reindex u (v h)) (by-eq (subst-comp τ σ A))
