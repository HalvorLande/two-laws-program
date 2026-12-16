{-# OPTIONS --safe --without-K #-}

module Wall1.RepresentDependentMaps where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.GenericSubstitutionNaturality
open import Wall1.TransportJoin using (_≈_; same; via; back; stock)
open import Wall1.TransportCongruence using (by-eq; apps; ren; move)
open import Wall1.FunIndexClosedSyntax using (Context; _▻_; slot; family)
open import Wall1.CompositionSyntax using (one; here; up; drop; under)
open import Wall1.FunIndexBackendClients using (Agree; sub)
import Wall1.FunIndexClosedSyntax as L
import Wall1.CompositionSyntax as C
import Wall1.SpecializeDiamond as S

private variable
  V W Z : Set
  Γ : Context V
  Δ : Context W
  Θ : Context Z
  A B t u x y : KTm V
  σ τ : Sub V W

-- Congruence of the old assignment judgment, including the
-- independent family check at a fresh generic index.
congr : L.Maps Γ Δ σ → Agree σ τ → L.Maps Γ Δ τ
congr {Γ = Γ} (L.assign d f) h =
  L.assign (L.conv d (apps (ren free (sub h (family Γ))) same))
    (λ {i} {A} p → L.conv (L.term (f p) (h i)) (sub h A))

private
  family-test : subst σ (family Γ) ≈ family Δ →
                L.Form (Δ ▻ k-unit-ty) (L.test Γ σ)
  family-test h = L.conv (L.at (L.var S.same)) (apps (ren free (back h)) same)

  -- The generic index is unchanged while a binder is inserted
  -- below it. The same square works for all dependent slot types.
  wk : Sub V (Lift V)
  wk i = k-var (free i)

  weaken : (a : KTm V) → subst wk a ≡ up a
  weaken a = trans (sym (rename-subst-fusion free id-sub a)) (cong up (subst-id a))

  twice : (a : KTm V) → subst (lift-sub wk) (up a) ≡ up (up a)
  twice a = trans (under wk a) (cong up (weaken a))

  exchange : L.Maps (Γ ▻ k-unit-ty) ((Γ ▻ A) ▻ k-unit-ty) (lift-sub wk)
  exchange {Γ = Γ} {A = A} =
    L.assign (family-test {σ = lift-sub wk} {Γ = Γ ▻ k-unit-ty}
                (by-eq (twice (family Γ)))) at-slot
    where
    at-slot : ∀ {i T} → slot (Γ ▻ k-unit-ty) i T →
              L.Der ((Γ ▻ A) ▻ k-unit-ty) (lift-sub wk i) (subst (lift-sub wk) T)
    at-slot {bound} h = L.conv (L.var S.same) (move (lift-sub wk) (stock h))
    at-slot {free i} (T , d , h) =
      L.conv (L.var (_ , (_ , d , S.same) , S.same))
        (via (back (by-eq (twice T))) (move (lift-sub wk) (stock h)))

  weak-map : L.Maps Γ (Γ ▻ A) wk
  weak-map {Γ = Γ} =
    L.assign (family-test {σ = wk} {Γ = Γ} (by-eq (weaken (family Γ))))
      λ {_} {T} h → L.conv (L.var (_ , h , S.same)) (back (by-eq (weaken T)))

  weak-term : L.Der Γ t B → L.Der (Γ ▻ A) (up t) (up B)
  weak-term {t = t} {B} d =
    L.conv (L.term (L.cut d weak-map) (by-eq (weaken t))) (by-eq (weaken B))

-- Extend on convertible representatives of the declared binder.
lift : ∀ {V W} {Γ : Context V} {Δ : Context W} {σ : Sub V W}
       {A : KTm V} {B : KTm W} → L.Maps Γ Δ σ → subst σ A ≈ B →
       L.Maps (Γ ▻ A) (Δ ▻ B) (lift-sub σ)
lift {Γ = Γ} {Δ} {σ} {A} {B} (L.assign d f) e =
  L.assign (L.conv (L.cut d exchange)
    (apps (by-eq (trans (twice (subst σ (family Γ)))
      (cong up (sym (under σ (family Γ)))))) same)) at-slot
  where
  at-slot : ∀ {i T} → slot (Γ ▻ A) i T →
            L.Der (Δ ▻ B) (lift-sub σ i) (subst (lift-sub σ) T)
  at-slot {bound} h = L.conv (L.var S.same)
    (via (ren free (back e)) (via (back (by-eq (under σ A))) (move (lift-sub σ) (stock h))))
  at-slot {free i} (T , d , h) =
    L.conv (weak-term (f d)) (via (back (by-eq (under σ T))) (move (lift-sub σ) (stock h)))

identity : L.Maps Γ Γ id-sub
identity {Γ = Γ} =
  L.assign (family-test {σ = id-sub} {Γ = Γ} (by-eq (subst-id (family Γ))))
    (λ {_} {T} h → L.conv (L.var h) (back (by-eq (subst-id T))))

compose : ∀ {ρ : Sub W Z} → L.Maps Γ Δ σ → L.Maps Δ Θ ρ → L.Maps Γ Θ (ρ ∘s σ)
compose {Γ = Γ} {σ = σ} {ρ = ρ} (L.assign d f) h =
  L.assign (L.conv (L.cut d (lift h same))
    (apps (by-eq (trans (under ρ (subst σ (family Γ))) (cong up (subst-comp ρ σ (family Γ))))) same))
    (λ {_} {T} p → L.conv (L.cut (f p) h) (by-eq (subst-comp ρ σ T)))

insert : L.Der Γ t A → L.Maps (Γ ▻ A) Γ (one t)
insert {Γ = Γ} {t} {A} d =
  L.assign (family-test {σ = one t} {Γ = Γ ▻ A} (by-eq (drop t (family Γ)))) at-slot
  where
  at-slot : ∀ {i T} → slot (Γ ▻ A) i T → L.Der Γ (one t i) (subst (one t) T)
  at-slot {bound} h = L.conv d (via (back (by-eq (drop t A))) (move (one t) (stock h)))
  at-slot {free i} (T , e , h) =
    L.conv (L.var e) (via (back (by-eq (drop t T))) (move (one t) (stock h)))

-- Changing the chosen representation of a binder gives an actual
-- typed identity map, even though slot lookup uses stock conversion.
change : A ≈ B → L.Maps (Γ ▻ A) (Γ ▻ B) id-sub
change {A = A} e = congr (lift identity (via (by-eq (subst-id A)) e))
  (λ i → by-eq (lift-sub-id i))

body : A ≈ B → L.Der (Γ ▻ A) t u → L.Der (Γ ▻ B) t u
body {t = t} {u} e d =
  L.conv (L.term (L.cut d (change e)) (by-eq (subst-id t))) (by-eq (subst-id u))

codomain : A ≈ B → L.Form (Γ ▻ A) t → L.Form (Γ ▻ B) t
codomain {t = t} e d = L.conv (L.cut d (change e)) (by-eq (subst-id t))
