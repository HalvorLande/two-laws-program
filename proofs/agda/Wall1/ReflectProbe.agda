{-# OPTIONS --safe --without-K #-}

-- A consumer may stop after an initial segment of the declared arguments.
-- Test exactly which residual lambdas would then be observable.
module Wall1.ReflectProbe where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; suc)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import LawV2.GenericSubstitutionNaturality
open import Wall1.SpecializeDiamond
open import Wall1.ReflectEta
import Wall1.CompositionSyntax as C
import Wall1.ConsumerSyntax as K

private variable
  V W : Set
  k n : Nat
  f g : KTm V

module Split {V : Set} {k n : Nat}
             (seen : Tel V k) (rest : Tel (LiftN k V) n)
             (f : KTm V) (b : KTm (LiftN n (LiftN k V))) where
  reconstructed = close seen (close rest b)

  -- Agreement at this prefix means agreement on *every* such call
  -- under every earlier assignment, by generic and specialize.
  PrefixAgreement = probe k f ≈ probe k reconstructed
  FullAgreement = probe n (probe k f) ≈ b
  Residual = Exposes rest (probe k f)

  sufficient : FullAgreement → Residual → PrefixAgreement
  sufficient h r = via (exact rest h r) (back (open-close seen (close rest b)))

  private
    compare : PrefixAgreement → probe k f ≈ close rest b
    compare h = via h (open-close seen (close rest b))

  required : PrefixAgreement → Residual
  required h = necessary rest (compare h)

  agreement : PrefixAgreement → FullAgreement
  agreement h = via (probe-cong n (compare h)) (open-close rest b)

-- A variable with an arbitrary spine never exposes a lambda. No
-- assumption is needed about the arguments (not even termination).
data Rigid {V : Set} : KTm V → Set where
  name : ∀ x → Rigid (k-var x)
  apply : ∀ {f} → Rigid f → ∀ a → Rigid (k-app f a)

private
  lift-rigid : (ρ : V → W) {f : KTm V} → Rigid f → Rigid (rename ρ f)
  lift-rigid ρ (name x) = name (ρ x)
  lift-rigid ρ (apply h a) = apply (lift-rigid ρ h) _

  one : Rigid f → f ⇒ g → Rigid g
  one (name x) var = name x
  one (apply h a) (app u v) = apply (one h u) _
  one (apply () a) (beta u v)

  many : Rigid f → f ↠ g → Rigid g
  many r stop = r
  many r (step h hs) = many (one r h) hs

  fresh-rigid : (k : Nat) {f : KTm V} → Rigid f → Rigid (probe k f)
  fresh-rigid 0 r = r
  fresh-rigid (suc k) r = fresh-rigid k (apply (lift-rigid free r) _)

  impossible : ∀ {A} {T : Tel (Lift V) n} {f : KTm V} →
               Rigid f → Prefix (tcons A T) f → K.Empty
  impossible () (next h p)

-- At every *proper* prefix the expanded and neutral maps differ,
-- even when the expanded body agrees at full saturation.
short : (seen : Tel V k) (rest : Tel (LiftN k V) (suc n))
        (f : KTm V) (b : KTm (LiftN (suc n) (LiftN k V))) →
        Rigid f → Split.PrefixAgreement seen rest f b → K.Empty
short {k = k} seen (tcons A T) f b r h with Split.required seen (tcons A T) f b h
... | g , p , l = impossible (many (fresh-rigid k r) p) l

-- An opaque client of the whole image can witness the difference.
-- The direct public call discipline does not supply such a client.
private
  unpack : ∀ (c : V) {a b : KTm V} → k-app (k-var c) a ↠ b →
           Σ (KTm V) (λ u → Σ (a ↠ u) (λ _ → b ≡ k-app (k-var c) u))
  unpack c stop = _ , stop , refl
  unpack c (step (app var h) p) with unpack c p
  ... | u , d , e = u , step h d , e

  payload : ∀ {a b f g : KTm V} → k-app f a ≡ k-app g b → a ≡ b
  payload refl = refl

observe : ∀ (c : V) {f g : KTm V} → k-app (k-var c) f ≈ k-app (k-var c) g → f ≈ g
observe c (meet _ h k) with unpack c h | unpack c k
... | u , p , e | v , q , d = via (forward p) (via (by-eq (payload (trans (sym e) d))) (back (forward q)))

-- The two-parameter dependent slot K : [z:U,b:P(z)] P(*).
-- The output type does not enter stock comparison of the terms.
module Return {V : Set} (P : KTm V) (x : V) where
  first-domain : Tel V 1
  first-domain = tcons k-unit-ty tnil

  second-domain : Tel (Lift V) 1
  second-domain = tcons (k-app (C.up P) C.here) tnil

  both : Tel V 2
  both = tcons k-unit-ty second-domain

  direct = k-var x
  body = probe 2 direct
  expanded = close both body

  all : (σ : Sub V W) (z b : KTm W) →
        k-app (k-app (subst σ direct) z) b ≈ k-app (k-app (subst σ expanded) z) b
  all σ z b = represents both {f = direct} same σ (z , b , tt)

  at-one : probe 1 direct ≈ probe 1 expanded → K.Empty
  at-one = short first-domain second-domain direct body (name x)

  at-none : direct ≈ expanded → K.Empty
  at-none = neutral x _ second-domain body

  whole : ∀ c → k-app (k-var c) direct ≈ k-app (k-var c) expanded → K.Empty
  whole c h = at-none (observe c h)

-- A separate failure occurs even between actual abstractions. At
-- constant family U both projections are available contextual bodies.
-- A delivered diagonal can be arbitrarily large and still miss a
-- distinction visible with two independent variables.
module Delivered (V : Set) where
  T : Tel V 2
  T = tcons k-unit-ty (tcons k-unit-ty tnil)

  left = close T (C.up C.here)
  right = close T C.here

  diagonal : (σ : Sub V W) (z : KTm W) →
    k-app (k-app (subst σ left) z) z ≈ k-app (k-app (subst σ right) z) z
  diagonal σ z = via (forward (step (app (beta (stay _) (stay _)) (stay _))
    (step (beta (stay _) (stay _)) stop)))
    (via (by-eq (C.drop z z)) (back (forward (step (app (beta (stay _) (stay _)) (stay _))
      (step (beta (stay _) (stay _)) stop)))))

  independent : probe 2 left ≈ probe 2 right → K.Empty
  independent h with unique (λ ()) (λ ())
    (via (back (open-close T (C.up C.here))) (via h (open-close T C.here)))
  ... | ()
