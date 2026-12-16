{-# OPTIONS --safe --without-K #-}

module Wall1.TransportReceipt where

-- One fixed receipt can be used at many sites in a predicate.
-- Its method stays fixed up to stock conversion under all local
-- binders. Beta substitution can duplicate the sites, but cannot
-- turn them into nested contractions of the same receipt.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.GenericSubstitutionNaturality
import Wall1.CompositionSyntax as C
import Wall1.ConsumerSyntax as K
import Wall1.SpecializeDiamond as S

private variable
  V W : Set
  a b c d m : KTm V

data Mark {V : Set} (m : KTm V) : KTm V → KTm V → Set where
  sort : ∀ {i} → Mark m (k-sort i) (k-sort i)
  var : ∀ {x} → Mark m (k-var x) (k-var x)
  glob : ∀ {g} → Mark m (k-global g) (k-global g)
  unitTy : Mark m (k-unit-ty) (k-unit-ty)
  star : Mark m (k-unit) (k-unit)
  pi : ∀ {A B a b} → Mark m A B → Mark (C.up m) a b → Mark m (k-pi A a) (k-pi B b)
  sig : ∀ {A B a b} → Mark m A B → Mark (C.up m) a b → Mark m (k-sigma A a) (k-sigma B b)
  lam : ∀ {A B a b} → Mark m A B → Mark (C.up m) a b → Mark m (k-lam A a) (k-lam B b)
  app : ∀ {f g a b} → Mark m f g → Mark m a b → Mark m (k-app f a) (k-app g b)
  pair : ∀ {A B a b u v} → Mark m A B → Mark m a b → Mark m u v → Mark m (k-pair A a u) (k-pair B b v)
  first : ∀ {a b} → Mark m a b → Mark m (k-fst a) (k-fst b)
  second : ∀ {a b} → Mark m a b → Mark m (k-snd a) (k-snd b)
  fire : ∀ {p u v} → u S.≈ m → v S.≈ m → Mark m (K.use p u k-unit) v

stay : (t : KTm V) → Mark m t t
stay (k-sort _) = sort
stay (k-var _) = var
stay (k-global _) = glob
stay k-unit-ty = unitTy
stay k-unit = star
stay (k-pi A t) = pi (stay A) (stay t)
stay (k-sigma A t) = sig (stay A) (stay t)
stay (k-lam A t) = lam (stay A) (stay t)
stay (k-app f a) = app (stay f) (stay a)
stay (k-pair A a b) = pair (stay A) (stay a) (stay b)
stay (k-fst p) = first (stay p)
stay (k-snd p) = second (stay p)

wk : (ρ : V → W) {i : KTm V} {j : KTm W} → rename ρ i ≡ j → rename (lift-ren ρ) (C.up i) ≡ C.up j
wk ρ {i} refl = trans (rename-comp (lift-ren ρ) free i) (sym (rename-comp free ρ i))

ren : (ρ : V → W) {j : KTm W} {t u : KTm V} → rename ρ m ≡ j → Mark m t u → Mark j (rename ρ t) (rename ρ u)
ren ρ e sort = sort
ren ρ e var = var
ren ρ e glob = glob
ren ρ e unitTy = unitTy
ren ρ e star = star
ren ρ e (pi p q) = pi (ren ρ e p) (ren (lift-ren ρ) (wk ρ e) q)
ren ρ e (sig p q) = sig (ren ρ e p) (ren (lift-ren ρ) (wk ρ e) q)
ren ρ e (lam p q) = lam (ren ρ e p) (ren (lift-ren ρ) (wk ρ e) q)
ren ρ e (app p q) = app (ren ρ e p) (ren ρ e q)
ren ρ e (pair p q r) = pair (ren ρ e p) (ren ρ e q) (ren ρ e r)
ren ρ e (first p) = first (ren ρ e p)
ren ρ e (second p) = second (ren ρ e p)
ren ρ refl (fire g h) = fire (S.respect (S.ren ρ) g) (S.respect (S.ren ρ) h)

record Agree (m : KTm V) (j : KTm W) (σ τ : Sub V W) : Set where
  constructor agree
  field
    vars : ∀ x → Mark j (σ x) (τ x)
    before : subst σ m ≡ j
    after : subst τ m ≡ j
open Agree

lift : {j : KTm W} {σ τ : Sub V W} → Agree m j σ τ →
       Agree (C.up m) (C.up j) (lift-sub σ) (lift-sub τ)
lift {m = m} {σ = σ} {τ} h = agree (λ { bound → var ; (free x) → ren free refl (vars h x) })
  (trans (C.under σ m) (cong C.up (before h))) (trans (C.under τ m) (cong C.up (after h)))

plug : {j : KTm W} {σ τ : Sub V W} {t u : KTm V} →
       Agree m j σ τ → Mark m t u → Mark j (subst σ t) (subst τ u)
plug h sort = sort
plug h (var {x}) = vars h x
plug h glob = glob
plug h unitTy = unitTy
plug h star = star
plug h (pi p q) = pi (plug h p) (plug (lift h) q)
plug h (sig p q) = sig (plug h p) (plug (lift h) q)
plug h (lam p q) = lam (plug h p) (plug (lift h) q)
plug h (app p q) = app (plug h p) (plug h q)
plug h (pair p q r) = pair (plug h p) (plug h q) (plug h r)
plug h (first p) = first (plug h p)
plug h (second p) = second (plug h p)
plug {σ = σ} {τ} h (fire e f) = fire (S.via (S.move σ e) (S.by-eq (before h)))
                                         (S.via (S.move τ f) (S.by-eq (after h)))

single : {s t : KTm (Lift V)} {a b : KTm V} →
         Mark (C.up m) s t → Mark m a b → Mark m (C.cut a s) (C.cut b t)
single {m = m} {a = a} {b} p q = plug {σ = C.one a} {τ = C.one b}
  (agree (λ { bound → q ; (free x) → var }) (C.drop a m) (C.drop b m)) p

receipt : (p m : KTm V) (q : KTm (Lift V)) → Mark m (C.cut (K.use p m k-unit) q) (C.cut m q)
receipt p m q = single (stay q) (fire S.same S.same)

cross : a S.⇒ b → Mark m a c → Σ _ (λ w → Σ (c S.⇒ w) (λ _ → Mark m b w))
cross S.sort sort = _ , S.sort , sort
cross S.var var = _ , S.var , var
cross S.glob glob = _ , S.glob , glob
cross S.unitTy unitTy = _ , S.unitTy , unitTy
cross S.star star = _ , S.star , star
cross (S.pi p q) (pi p′ q′) with cross p p′ | cross q q′
... | _ , p₁ , p₂ | _ , q₁ , q₂ = _ , S.pi p₁ q₁ , pi p₂ q₂
cross (S.sig p q) (sig p′ q′) with cross p p′ | cross q q′
... | _ , p₁ , p₂ | _ , q₁ , q₂ = _ , S.sig p₁ q₁ , sig p₂ q₂
cross (S.lam p q) (lam p′ q′) with cross p p′ | cross q q′
... | _ , p₁ , p₂ | _ , q₁ , q₂ = _ , S.lam p₁ q₁ , lam p₂ q₂
cross (S.app p q) (app p′ q′) with cross p p′ | cross q q′
... | _ , p₁ , p₂ | _ , q₁ , q₂ = _ , S.app p₁ q₁ , app p₂ q₂
cross (S.pair p q r) (pair p′ q′ r′) with cross p p′ | cross q q′ | cross r r′
... | _ , p₁ , p₂ | _ , q₁ , q₂ | _ , r₁ , r₂ = _ , S.pair p₁ q₁ r₁ , pair p₂ q₂ r₂
cross (S.first p) (first p′) with cross p p′
... | _ , p₁ , p₂ = _ , S.first p₁ , first p₂
cross (S.second p) (second p′) with cross p p′
... | _ , p₁ , p₂ = _ , S.second p₁ , second p₂
cross (S.app (S.app (S.app S.glob p) q) S.star) (fire e f) =
  _ , S.stay _ , fire (S.via (S.back (S.forward (S.step q S.stop))) e) f
cross (S.beta p q) (app (lam _ h) k) with cross p h | cross q k
... | _ , u , e | _ , v , f = _ , S.beta u v , single e f
cross (S.fstβ p) (first (pair _ h _)) with cross p h
... | _ , u , e = _ , S.fstβ u , e
cross (S.sndβ p) (second (pair _ _ h)) with cross p h
... | _ , u , e = _ , S.sndβ u , e

follow : a S.↠ b → Mark m a c → Σ _ (λ w → Σ (c S.↠ w) (λ _ → Mark m b w))
follow S.stop h = _ , S.stop , h
follow (S.step p q) h with cross p h
... | _ , u , v with follow q v
... | _ , i , j = _ , S.step u i , j
