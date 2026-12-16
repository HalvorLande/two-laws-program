{-# OPTIONS --safe --without-K #-}

module Wall1.TransportParallel where

-- Parallel Unit computation, including nested sites in the method.
-- This is used only to test the stronger conversion relation.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.GenericSubstitutionNaturality
import Wall1.CompositionSyntax as C
import Wall1.ConsumerSyntax as K
import Wall1.SpecializeDiamond as S

private variable
  V W : Set
  a b c d : KTm V

infix 4 _▷_
data _▷_ {V : Set} : KTm V → KTm V → Set where
  sort : ∀ {i} → k-sort i ▷ k-sort i
  var : ∀ {x} → k-var x ▷ k-var x
  glob : ∀ {g} → k-global g ▷ k-global g
  unitTy : k-unit-ty ▷ k-unit-ty
  star : k-unit ▷ k-unit
  pi : ∀ {A B a b} → A ▷ B → a ▷ b → k-pi A a ▷ k-pi B b
  sig : ∀ {A B a b} → A ▷ B → a ▷ b → k-sigma A a ▷ k-sigma B b
  lam : ∀ {A B a b} → A ▷ B → a ▷ b → k-lam A a ▷ k-lam B b
  app : ∀ {f g a b} → f ▷ g → a ▷ b → k-app f a ▷ k-app g b
  pair : ∀ {A B a b u v} → A ▷ B → a ▷ b → u ▷ v → k-pair A a u ▷ k-pair B b v
  first : ∀ {a b} → a ▷ b → k-fst a ▷ k-fst b
  second : ∀ {a b} → a ▷ b → k-snd a ▷ k-snd b
  fire : ∀ {p m n} → m ▷ n → K.use p m k-unit ▷ n

stay : (t : KTm V) → t ▷ t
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

ren : (ρ : V → W) {t u : KTm V} → t ▷ u → rename ρ t ▷ rename ρ u
ren ρ sort = sort
ren ρ var = var
ren ρ glob = glob
ren ρ unitTy = unitTy
ren ρ star = star
ren ρ (pi p q) = pi (ren ρ p) (ren (lift-ren ρ) q)
ren ρ (sig p q) = sig (ren ρ p) (ren (lift-ren ρ) q)
ren ρ (lam p q) = lam (ren ρ p) (ren (lift-ren ρ) q)
ren ρ (app p q) = app (ren ρ p) (ren ρ q)
ren ρ (pair p q r) = pair (ren ρ p) (ren ρ q) (ren ρ r)
ren ρ (first p) = first (ren ρ p)
ren ρ (second p) = second (ren ρ p)
ren ρ (fire e) = fire (ren ρ e)

Pointwise : Sub V W → Sub V W → Set
Pointwise σ τ = ∀ x → σ x ▷ τ x

lift : {σ τ : Sub V W} → Pointwise σ τ → Pointwise (lift-sub σ) (lift-sub τ)
lift h bound = var
lift h (free x) = ren free (h x)

plug : {σ τ : Sub V W} {t u : KTm V} → Pointwise σ τ → t ▷ u → subst σ t ▷ subst τ u
plug h sort = sort
plug h (var {x}) = h x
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
plug h (fire e) = fire (plug h e)

single : {s t : KTm (Lift V)} {a b : KTm V} → s ▷ t → a ▷ b → C.cut a s ▷ C.cut b t
single {a = a} {b} p q = plug {σ = C.one a} {τ = C.one b} (λ { bound → q ; (free x) → var }) p


-- Commute parallel Unit computation with stock parallel reduction.
cross : a S.⇒ b → a ▷ c → Σ _ (λ w → Σ (c S.⇒ w) (λ _ → b ▷ w))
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
cross (S.app (S.app (S.app S.glob p) q) S.star) (fire h) with cross q h
... | _ , l , r = _ , l , fire r
cross (S.beta p q) (app (lam _ h) k) with cross p h | cross q k
... | _ , u , e | _ , v , f = _ , S.beta u v , single e f
cross (S.fstβ p) (first (pair _ h _)) with cross p h
... | _ , u , e = _ , S.fstβ u , e
cross (S.sndβ p) (second (pair _ _ h)) with cross p h
... | _ , u , e = _ , S.sndβ u , e

follow : a S.↠ b → a ▷ c → Σ _ (λ w → Σ (c S.↠ w) (λ _ → b ▷ w))
follow S.stop h = _ , S.stop , h
follow (S.step p q) h with cross p h
... | _ , u , v with follow q v
... | _ , i , j = _ , S.step u i , j

diamond : a ▷ b → a ▷ c → Σ _ (λ w → Σ (c ▷ w) (λ _ → b ▷ w))
diamond sort sort = _ , sort , sort
diamond var var = _ , var , var
diamond glob glob = _ , glob , glob
diamond unitTy unitTy = _ , unitTy , unitTy
diamond star star = _ , star , star
diamond (pi p q) (pi p′ q′) with diamond p p′ | diamond q q′
... | _ , p₁ , p₂ | _ , q₁ , q₂ = _ , pi p₁ q₁ , pi p₂ q₂
diamond (sig p q) (sig p′ q′) with diamond p p′ | diamond q q′
... | _ , p₁ , p₂ | _ , q₁ , q₂ = _ , sig p₁ q₁ , sig p₂ q₂
diamond (lam p q) (lam p′ q′) with diamond p p′ | diamond q q′
... | _ , p₁ , p₂ | _ , q₁ , q₂ = _ , lam p₁ q₁ , lam p₂ q₂
diamond (app p q) (app p′ q′) with diamond p p′ | diamond q q′
... | _ , p₁ , p₂ | _ , q₁ , q₂ = _ , app p₁ q₁ , app p₂ q₂
diamond (pair p q r) (pair p′ q′ r′) with diamond p p′ | diamond q q′ | diamond r r′
... | _ , p₁ , p₂ | _ , q₁ , q₂ | _ , r₁ , r₂ = _ , pair p₁ q₁ r₁ , pair p₂ q₂ r₂
diamond (first p) (first p′) with diamond p p′
... | _ , p₁ , p₂ = _ , first p₁ , first p₂
diamond (second p) (second p′) with diamond p p′
... | _ , p₁ , p₂ = _ , second p₁ , second p₂
diamond (app (app (app glob _) h) star) (fire k) with diamond h k
... | _ , u , v = _ , u , fire v
diamond (fire k) (app (app (app glob _) h) star) with diamond k h
... | _ , u , v = _ , fire u , v
diamond (fire h) (fire k) = diamond h k
