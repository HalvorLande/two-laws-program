{-# OPTIONS --safe --without-K #-}

-- Saturated calls survive replacing the hidden entries of a backend
-- assignment by public bodies. In particular the theorem applies to
-- the types of later declarations, not only to delivered final terms.
module Wall1.ReflectAssignment where

open import Wall1.ReflectSyntax hiding (back)
open import Wall1.ReflectReadback using (plugged; loaded)
open import Wall1.ReflectFusion using (Matches; both; lift-match; fuse; local-law; up-match)
import Wall1.CompositionSyntax as C
import Wall1.ConsumerSyntax as K
import Wall1.SpecializeDiamond as S
import Wall1.ReflectEta as E
import LawV2.GenericSubstitutionNaturality as G
open S using (_≈_; via; by-eq; back)
open G using (LiftN; liftN-sub)

private variable V W : Set

size : List Expr → Nat
size [] = 0
size (_ ∷ xs) = suc (size xs)

many : (n : Nat) → Env V → Env (LiftN n V)
many zero γ = γ
many (suc n) γ = many n (bind γ)

abstracted : ∀ {σ : Sub V W} {γ δ} → Matches σ γ δ → ∀ n →
  Matches (liftN-sub n σ) (many n γ) (many n δ)
abstracted h zero = h
abstracted h (suc n) = abstracted (lift-match h) n

-- A generic probe compares the n fresh applications, never the
-- unapplied objects. Missing formal arguments are padded by the point.
record Exposure (Ξ : Context) (H : Nat → KTm V) (γ : Env V) (σ : Images) : Set where
  constructor observe
  field
    test : ∀ {i As B} → Slot Ξ i (decl As B) →
      E.probe (size As) (H i) ≈ emit (many (size As) (clear γ)) (σ i)
    visible : ∀ {i As B} → Slot Ξ i (decl As B) → Face (σ i)
open Exposure public

weaken-test : ∀ {Ξ σ} {H : Nat → KTm V} {γ} → Exposure Ξ H γ σ →
  Exposure Ξ (C.up ∘ H) (bind γ) σ
test (weaken-test {σ = σ} {H = H} {γ} h) {i} {As} s = via
  (by-eq (cong (E.probe n) (G.rename-as-subst free (H i))))
  (via (by-eq (sym (E.probe-map n (k-var ∘ free) (H i))))
       (via (S.move (liftN-sub n (k-var ∘ free)) (test h s))
            (by-eq (fuse (abstracted (up-match (clear γ)) n) (σ i)))))
  where n = size As
visible (weaken-test h) s = visible h s

source : (Nat → KTm V) → Env V → Env V
source H γ = env H (arg γ)

-- Saturation is a structural side condition, with no typing premises.
mutual
  data Sat (Ξ : Context) : Expr → Set where
    sort-ok : ∀ {i} → Sat Ξ (sort i)
    loc-ok : ∀ {i} → Sat Ξ (local i)
    unit-ok : Sat Ξ unit-type
    point-ok : Sat Ξ point
    slot-ok : ∀ {i As B as} → Slot Ξ i (decl As B) → size As ≡ size as →
              AllSat Ξ as → Sat Ξ (meta i as)
    elim-ok : ∀ {A b t} → Sat Ξ A → Sat Ξ b → Sat Ξ t → Sat Ξ (elim A b t)

  data AllSat (Ξ : Context) : List Expr → Set where
    empty-ok : AllSat Ξ []
    next-ok : ∀ {a as} → Sat Ξ a → AllSat Ξ as → AllSat Ξ (a ∷ as)

mutual
  surface : ∀ {Ξ σ} {H : Nat → KTm V} {γ e} → Exposure Ξ H γ σ → Sat Ξ e → Face (act σ e)
  surface h sort-ok = universe
  surface h loc-ok = variable′
  surface h unit-ok = owner
  surface h point-ok = star
  surface h (slot-ok s _ as) = plugged (loaded {ρ = pad} (λ i → star) (surfaces h as)) (visible h s)
  surface h (elim-ok a b t) = action (surface h a) (surface h b) (surface h t)

  surfaces : ∀ {Ξ σ} {H : Nat → KTm V} {γ es} → Exposure Ξ H γ σ → AllSat Ξ es → Faces (acts σ es)
  surfaces h empty-ok = []ᶠ
  surfaces h (next-ok a as) = surface h a ∷ᶠ surfaces h as

tuple : (γ : Env V) → ∀ as → E.Args (size as) V
tuple γ [] = G.tt
tuple γ (a ∷ as) = emit γ a , tuple γ as

load-env : Env V → Env V → List Expr → Env V
load-env γ δ [] = δ
load-env γ δ (a ∷ as) = load-env γ (enter δ (emit γ a)) as

supply : ∀ (γ : Env W) {δ : Env V} {τ : Env W} {s} → Matches s δ τ → ∀ as →
  Matches (E.fill (size as) s (tuple γ as)) (many (size as) δ) (load-env γ τ as)
supply γ h [] = h
supply γ {δ} {τ} {s} h (a ∷ as) = supply γ {bind δ} {enter τ (emit γ a)}
  {E.extend s (emit γ a)} (both
    (λ i → trans (G.subst-rename-fusion (E.extend s (emit γ a)) free (head δ i)) (Matches.heads h i))
    (λ { zero → refl ; (suc i) →
      trans (G.subst-rename-fusion (E.extend s (emit γ a)) free (arg δ i)) (Matches.args h i) })) as

loaded-law : ∀ (γ δ : Env V) ρ → (∀ i → head γ i ≡ head δ i) →
  (∀ i → emit γ (ρ i) ≡ arg δ i) → ∀ as e →
  emit (load-env γ δ as) e ≡ emit γ (plug (load ρ as) e)
loaded-law γ δ ρ h a [] e = sym (local-law γ δ ρ h a e)
loaded-law γ δ ρ h a (x ∷ xs) e = loaded-law γ (enter δ (emit γ x)) (push x ρ) h
  (λ { zero → refl ; (suc i) → a i }) xs e

feed-law : (γ : Env V) → ∀ as f → E.run (size as) f (tuple γ as) ≡ feed γ f as
feed-law γ [] f = refl
feed-law γ (a ∷ as) f = feed-law γ as (k-app f (emit γ a))

instantiate : (γ : Env V) → ∀ as f e →
  E.probe (size as) f ≈ emit (many (size as) (clear γ)) e →
  feed γ f as ≈ emit γ (fill e as)
instantiate γ as f e h = via (by-eq (sym (feed-law γ as f))) (via
  (by-eq (cong (λ u → E.run n u (tuple γ as)) (sym (G.subst-id f))))
  (via (by-eq (sym (E.instance-law n G.id-sub (tuple γ as) f)))
    (via (S.move (E.fill n G.id-sub (tuple γ as)) h)
      (by-eq (trans (fuse (supply γ {clear γ} {clear γ} {G.id-sub}
        (both (λ i → G.subst-id _) (λ i → refl)) as) e)
        (loaded-law γ (clear γ) pad (λ _ → refl) (λ _ → refl) as e))))))
  where n = size as

same-size : ∀ σ as → size as ≡ size (acts σ as)
same-size σ [] = refl
same-size σ (a ∷ as) = cong suc (same-size σ as)

resize : ∀ {n m} {f : KTm V} {γ e} → n ≡ m →
  E.probe n f ≈ emit (many n γ) e → E.probe m f ≈ emit (many m γ) e
resize refl h = h

app-cong : ∀ {f g a b : KTm V} → f ≈ g → a ≈ b → k-app f a ≈ k-app g b
app-cong p q = via (S.respect (λ h → S.app h (S.stay _)) p)
                   (S.respect (λ h → S.app (S.stay _) h) q)

mutual
  agree : ∀ {Ξ σ} {H : Nat → KTm V} {γ e} → Exposure Ξ H γ σ → Sat Ξ e →
          emit (source H γ) e ≈ emit γ (act σ e)
  agree h sort-ok = S.same
  agree h loc-ok = S.same
  agree h unit-ok = S.same
  agree h point-ok = S.same
  agree {σ = σ} {H} {γ} h (slot-ok {i} {as = as} s k u) = via
    (agree-args h u {f = H i} S.same)
    (instantiate γ (acts σ as) (H i) (σ i)
       (resize {γ = clear γ} {e = σ i} (trans k (same-size σ as)) (test h s)))
  agree h (elim-ok a b t) =
    app-cong (app-cong (app-cong S.same
      (S.respect (λ r → S.lam S.unitTy r) (agree (weaken-test h) a))) (agree h b)) (agree h t)

  agree-args : ∀ {Ξ σ} {H : Nat → KTm V} {γ as} → Exposure Ξ H γ σ → AllSat Ξ as →
    ∀ {f g} → f ≈ g → feed (source H γ) f as ≈ feed γ g (acts σ as)
  agree-args h empty-ok p = p
  agree-args h (next-ok a as) p = agree-args h as (app-cong p (agree h a))

domains : ∀ {Ξ σ} {H : Nat → KTm V} {γ As B} → Exposure Ξ H γ σ →
  AllSat Ξ As → Sat Ξ B → row (source H γ) As B ≈ row γ (acts σ As) (act σ B)
domains h empty-ok b = agree h b
domains h (next-ok a as) b = via (S.respect (λ r → S.pi r (S.stay _)) (agree h a))
  (S.respect (λ r → S.pi (S.stay _) r) (domains (weaken-test h) as b))
