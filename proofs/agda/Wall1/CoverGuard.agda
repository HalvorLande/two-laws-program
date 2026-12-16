{-# OPTIONS --safe --without-K #-}

module Wall1.CoverGuard where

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

open import Wall1.CoverInverse using (Form)
open import Wall1.CoverImage using (Run; inverse; allowed)
open import Wall1.CoverForward using (Presented; Allowed; forward)
open import Wall1.ReflectBackend using (Lookup; Has; add; family)
import Wall1.ReflectBackend as B
import Wall1.ReflectReduction as D
import Wall1.ReflectSubject as H
import Wall1.CoverInverse as I
open S using (_≈_; via; same; by-eq; respect)
private variable
  Z V : Set
  M : Z → Set
  i : Z → V
  δ : V → Nat
  L : Lookup V
  n : Nat
  a t A : KTm V
  σ : Sub V V

-- An independently stated restriction on the type of the replaced
-- slot. After weakening and one argument it cannot be a Unit family.
Blocked : Lookup V → V → Set₁
Blocked {V} L x = ∀ {T} → L x T → ∀ {W : Set} (r : V → W) {A B} →
  rename r T ≈ k-pi A B → ∀ a → C.cut a B ≈ family → K.Empty

above : ∀ {x} → Blocked L x → Blocked (add L A) (free x)
above {x = x} h (T , p , e) r d a =
  h p (r ∘ free) (via (by-eq (sym (rename-comp r free T))) (via (respect (S.ren r) e) d)) a

excludes : ∀ {x} → Blocked L x → Has L (k-app (k-var x) a) family → K.Empty
excludes {a = a} h (B.app (B.ref {A = A} p e) _ f) =
  h p id (via (by-eq (rename-id A)) e) a f
excludes h (B.app (B.other ()) _ _)
excludes h (B.other ())

-- Useful sufficient condition independent of the argument types.
-- The two-argument result is constant in its parameters and cannot
-- become Sort 0 by renaming. P(*) and Unit both satisfy this.
data-slot : ∀ {x A B D} → (∀ {T} → L x T → T ≈ k-pi A (k-pi B (C.up (C.up D)))) →
            (∀ {W : Set} (r : _ → W) → rename r D ≈ k-sort 0 → K.Empty) → Blocked L x
data-slot {A = A} {B} {D} type away p r d a e
  with B.split (via (S.back (respect (S.ren r) (type p))) d)
... | _ , c with B.split (via (S.move (C.one a) c) e)
... | _ , k = away r (S.via (S.by-eq (sym (finish r a D))) (S.move (C.one k-unit) k))
  where
  finish : ∀ {V W : Set} (r : V → W) a (D : KTm V) →
     C.cut k-unit (subst (lift-sub (C.one a)) (rename (lift-ren (lift-ren r)) (C.up (C.up D))))
       ≡ rename r D
  finish r a D = trans (cong (λ t → C.cut k-unit (subst (lift-sub (C.one a)) t))
    (trans (rename-comp (lift-ren (lift-ren r)) free (C.up D))
      (sym (rename-comp free (lift-ren r) (C.up D)))))
    (trans (cong (C.cut k-unit) (C.under (C.one a) (rename (lift-ren r) (C.up D))))
      (trans (C.drop k-unit (C.cut a (rename (lift-ren r) (C.up D))))
        (trans (cong (C.cut a) (trans (rename-comp (lift-ren r) free D)
           (sym (rename-comp free r D)))) (C.drop a (rename r D)))))

point-data : ∀ {x A B p} →
             (∀ {T} → L x T → T ≈ k-pi A (k-pi B (C.up (C.up (k-app (k-var p) k-unit))))) →
             Blocked L x
point-data {L = L} {x = x} {p = p} ty = data-slot {L = L} {x = x} {D = k-app (k-var p) k-unit} ty away
  where
  away : ∀ {W : Set} (r : _ → W) → k-app (k-var (r p)) k-unit ≈ k-sort 0 → K.Empty
  away r e with S.unique (λ { (K.ap₁ ()) ; (K.ap₂ ()) }) (λ ()) e
  ... | ()

Safe : Lookup V → (Z → Set) → (Z → V) → Set₁
Safe L M i = ∀ x → M x → Blocked L (i x)

private
  absurd : ∀ {A : Set} → K.Empty → A
  absurd ()

  input : ∀ {a T} → Has L (k-app (k-global 0) a) T → Has L a family
  input (B.app (B.global-E p) a q) = B.change a (S.back (Agda.Builtin.Sigma.fst (B.split p)))
  input (B.app (B.other ()) _ _)
  input (B.other ())

strip : Safe L M i → Form M i δ n t → Has L t A → Public δ n t
strip h I.universe d = P.level
strip h I.owner d = P.unit
strip h I.point d = P.star
strip h (I.name x) d = P.name x
strip h (I.feed p q) (B.app f a _) = P.feed (strip h p f) (strip h q a)
strip h (I.feed p q) (B.other ())
strip h (I.partial {x} m p) d = absurd (excludes (h x m) (input d))
strip {L = L} {i = i} h (I.motive p) d with input d
... | B.fn b _ = P.motive (strip (λ x m → above {L = L} {A = k-unit-ty} {x = i x} (h x m)) p b)
... | B.other ()

-- The actual generic body need not be given in normal form.
reflect : ∀ {M} → Safe L M id → Run δ M σ → D.Strict L t A →
          Presented δ (subst σ t) → Presented δ t
reflect {t = t} h r d p with inverse {a = t} r p
... | u , q , f = u , strip h f (D.embed (H.reduce d q)) , S.forward q

preserve : Allowed δ σ → Presented δ t → Presented δ (subst σ t)
preserve {σ = σ} h (u , p , e) with forward h p
... | v , q , k = v , q , via (S.move σ e) k
