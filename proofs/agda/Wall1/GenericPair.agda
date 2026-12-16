{-# OPTIONS --safe --without-K #-}

module Wall1.GenericPair where

open import Agda.Builtin.Equality using (_≡_; refl)
open import LawV2.GenericSubstitutionNaturality
open import Wall1.SpecializeDiamond
open import Wall1.SpecializeMaps using (Image; nf; image; correct; apps)
open import Wall1.ForkTree using (Tree; hole; point; inert; subst-eval; compose)
open import Wall1.ForkFactor using (Slot; P; assign)
open import Wall1.GenericCall using (Source)
open import Wall1.GenericTemplate using (form; native)
open import Wall1.GenericObservation using (Solution; module Lower; unchanged)
open import Wall1.GenericFixed using (Trivial; leave; freeze; from-right)
open import Wall1.GenericRight as G using ()
import Wall1.ConsumerSyntax as K
import Wall1.SpecializeInert as I
import Wall1.ForkFactor as F
import Wall1.CompositionSyntax as C

private variable
  V W : Set
  t s : Tree

-- For any solution at all, every substitution for which the two new
-- observations can be normalized commutes with reading up to conversion.
change : (ρ : Sub V W) (t : Tree) (g a : KTm V) →
         subst ρ (form t g a) ≡ form t (subst ρ g) (subst ρ a)
change ρ t g a = cong (k-app (subst ρ g)) (subst-eval ρ t a)

on-images : (r : Solution t s) (ρ : Sub V W) (g a : KTm V)
            (i : Image (form t g k-unit)) (j : Image (form t g a))
            (k : Image (form t (subst ρ g) k-unit))
            (l : Image (form t (subst ρ g) (subst ρ a))) →
            subst ρ (Solution.read r (nf i) (nf j)) ≈ Solution.read r (nf k) (nf l)
on-images {s = s} r ρ g a i j k l = via (move ρ (Solution.works r g a i j))
  (via (by-eq (change ρ s g a)) (back (Solution.works r _ _ k l)))

private
  p x : KTm Source
  p = k-var (free P)
  x = k-var bound

  α : Tree → Sub Source Source
  α t = lift-sub (assign t)

  clean : ∀ {a : KTm Source} → I.Inert a → Normal (k-app p a)
  clean h (K.ap₁ ())
  clean h (K.ap₂ q) = I.inert-normal h q

  test : (r : Solution t s) →
         Solution.read r (form t p k-unit) (form t p x) ≈ form s p x
  test {t} r = Solution.works r p x
    (image _ (clean (native t I.pt)) same) (image _ (clean (inert t)) same)

-- The only extra input is the generic related pair P(*) and P(u).
-- Neither independent variables for the two observations nor
-- commutation on arbitrary pairs is needed to derive the restriction.
Square : Solution t s → Set
Square {t} r = subst (α t) (Solution.read r (form hole p k-unit) (form hole p x)) ≈
               Solution.read r (form t p k-unit) (form t p x)

forces : (r : Solution t s) → Square r → Trivial t s
forces {t} {s} r h = from-right (Lower.same-point t s r)
  (G.required t s (k-lam k-unit-ty (Solution.read r (form hole p k-unit) (form hole p x)))
    (respect (lam unitTy) (via h (test r))))

-- In this stronger interface a reader has to work stably and
-- naturally even when the pair is given independently.
record Total (t s : Tree) : Set₁ where
  field
    solution : Solution t s
  open Solution solution
  field
    stable : ∀ {V} {a a′ b b′ : KTm V} → a ≈ a′ → b ≈ b′ → read a b ≈ read a′ b′
    natural : ∀ {V W} (ρ : Sub V W) (a b : KTm V) →
              subst ρ (read a b) ≈ read (subst ρ a) (subst ρ b)

private
  supply : (t : Tree) (a : KTm Source) → subst (α t) (k-app p a) ≈ form t p (subst (α t) a)
  supply t a = via (apps (by-eq raised) same) (Q.apply-family (free P) t _)
    where
    import Wall1.GenericCallPaths as Q
    raised : C.up (F.family P t) ≡ F.family (free P) t
    raised = trans (cong C.up (sym (subst-id (F.family P t))))
      (trans (rename-subst-fusion free id-sub (F.family P t)) (F.change (k-var ∘ free) P t))

square : (r : Total t s) → Square (Total.solution r)
square {t} r = via (Total.natural r (α t) (k-app p k-unit) (k-app p x))
  (Total.stable r (supply t k-unit) (supply t x))

necessary : Total t s → Trivial t s
necessary r = forces (Total.solution r) (square r)

sufficient : Trivial t s → Total t s
sufficient (leave refl) = record
  { solution = unchanged ; stable = λ _ h → h ; natural = λ _ _ _ → same }
sufficient {t} (freeze refl) = record
  { solution = record
    { read = λ a b → a
    ; works = λ g a i j → via (back (correct i))
        (by-eq (cong (k-app g) (compose t point a))) }
  ; stable = λ h _ → h
  ; natural = λ _ _ _ → same }
