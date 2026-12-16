{-# OPTIONS --safe --without-K #-}

-- One checked counterexample for all panels of erasing public binary
-- bodies. Missing positions may differ across the tests. A single
-- public control is indistinguishable from the same nonpublic answer
-- under every such substitution.
module Wall1.CoverErase where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import LawV2.GenericSubstitutionNaturality
open import LawV2.SelfContainmentGenerativity using (_⊎_; inl; inr)
open import Wall1.CoverBody using (Uses; hit; left; right; below; Both; covers; slots; fill)
open import Wall1.CoverForward using (Presented; Allowed; keep; replace; forward)
open import Wall1.ReflectFixed using (Public; extend; name; feed)
open import Wall1.ReflectSelector using
  (Slot; ar; P; v; w; S; z; b; long; choose; hidden; identity; invisible)
open import Wall1.ReflectAssignment using (app-cong)
open import Wall1.ReflectBackend using (_×_)
import Wall1.ReflectFixed as F
import Wall1.CompositionSyntax as C
import Wall1.ConsumerSyntax as K
import Wall1.ReflectReduction as D
import Wall1.SpecializeDiamond as R
open R using (_≈_; via; back; same; by-eq)

private variable
  V W : Set
  α : V → Nat
  n : Nat
  t : KTm V

-- An agreement need only be supplied at occurrences. The motive is
-- the only possible binder, with literal Unit annotation.
agreement : ∀ {σ τ : Sub V W} → Public α n t → (∀ i → Uses i t → σ i ≡ τ i) →
            subst σ t ≡ subst τ t
agreement F.star h = refl
agreement F.unit h = refl
agreement F.level h = refl
agreement (name i) h = h i hit
agreement (feed p q) h = cong₂ k-app
  (agreement p (λ i u → h i (left u)))
  (agreement q (λ i u → h i (right u)))
agreement {σ = σ} {τ} (F.motive {A} p) h =
  cong (λ x → k-app (k-global 0) (k-lam k-unit-ty x))
    (agreement {σ = lift-sub σ} {lift-sub τ} p lift)
  where
  lift : ∀ i → Uses i A → lift-sub σ i ≡ lift-sub τ i
  lift bound _ = refl
  lift (free i) u = cong C.up (h i (right (below u)))

double : (a d : KTm V) (T : KTm (Lift (Lift V))) →
  C.cut d (subst (lift-sub (C.one a)) T) ≡ fill id T a d
double a d T = trans (subst-comp (C.one d) (lift-sub (C.one a)) T) (subst-cong ok T)
  where
  ok : (C.one d ∘s lift-sub (C.one a)) ≗ slots id a d
  ok bound = refl
  ok (free bound) = C.drop d a
  ok (free (free i)) = refl

apply : KTm V → KTm V → KTm V → KTm V
apply g a d = k-app (k-app g a) d

compute : ∀ {A B} (T : KTm (Lift (Lift V))) a d →
  apply (k-lam A (k-lam B T)) a d ≈ fill id T a d
compute T a d = via (R.forward
  (R.step (R.app (R.beta (R.stay _) (R.stay a)) (R.stay d))
    (R.step (R.beta (R.stay _) (R.stay d)) R.stop))) (by-eq (double a d T))

Erases : KTm (Lift (Lift V)) → Set
Erases T = (Uses (free bound) T → K.Empty) ⊎ (Uses bound T → K.Empty)

-- Hold the domain annotations arbitrary. The subsequent typed
-- instance checks them separately.
module Erase {V : Set} {α : V → Nat} {A : KTm V} {B T} (p : Public (extend (extend α)) 0 T) where
  g = k-lam A (k-lam B T)

  first : (Uses (free bound) T → K.Empty) → ∀ a a′ d → apply g a d ≈ apply g a′ d
  first miss a a′ d = via (compute T a d)
    (via (by-eq (agreement {σ = slots id a d} {slots id a′ d} p agree))
      (back (compute T a′ d)))
    where
    agree : ∀ i → Uses i T → slots id a d i ≡ slots id a′ d i
    agree bound _ = refl
    agree (free bound) u with miss u
    ... | ()
    agree (free (free i)) _ = refl

  second : (Uses bound T → K.Empty) → ∀ a d d′ → apply g a d ≈ apply g a d′
  second miss a d d′ = via (compute T a d)
    (via (by-eq (agreement {σ = slots id a d} {slots id a d′} p agree))
      (back (compute T a d′)))
    where
    agree : ∀ i → Uses i T → slots id a d i ≡ slots id a d′ i
    agree bound u with miss u
    ... | ()
    agree (free bound) _ = refl
    agree (free (free i)) _ = refl

  -- The path to the difference takes a right turn and then a left
  -- turn. Either missing input removes it.
  hide : Erases T → ∀ a d h → apply g a (apply g h d) ≈ apply g a (apply g a d)
  hide (inl miss) a d h = app-cong same (first miss h a d)
  hide (inr miss) a d h = second miss a _ _

-- The extra inner S on the public side matters. When a body ignores
-- the left argument it may still wrap its right argument twice.
mask : KTm Slot
mask = choose (k-var v) (choose (k-var v) (k-var w))

visible : Public ar 0 mask
visible = feed (feed (name S) (name v)) (feed (feed (name S) (name v)) (name w))

different : long ≈ mask → K.Empty
different = invisible visible

-- Explicit stock types for the earlier example in ReflectSelector.
-- The names are in order P, v, w, S, z, b. None of their types mention S.
base = k-app (k-var P) k-unit
selector = k-pi base (k-pi (C.up base) (C.up (C.up base)))

type-of : Slot → KTm Slot
type-of P = k-pi k-unit-ty (k-sort 0)
type-of v = base
type-of w = base
type-of S = selector
type-of z = k-unit-ty
type-of b = k-app (k-var P) (k-var z)

L : Slot → KTm Slot → Set
L i A = type-of i ≡ A

ref : ∀ i → D.Strict L (k-var i) (type-of i)
ref i = D.var refl same

payload : D.Strict L (hidden (k-var z)) base
payload = D.app
  (D.app (D.app (D.app (D.global same) motive same) method same) (ref z)
    (R.forward (R.step (R.beta (R.stay _) R.var) R.stop)))
  (ref b) same
  where
  formed : D.Strict L base (k-sort 0)
  formed = D.app (ref P) (D.point same) same

  motive : D.Strict L (k-lam k-unit-ty Wall1.ReflectSelector.A) (type-of P)
  motive = D.lam (D.owner same)
    (D.pi (D.app (D.wk (ref P)) (D.var same same) same)
          (D.wk (D.wk formed)) same) same

  method : D.Strict L identity (k-app (k-lam k-unit-ty Wall1.ReflectSelector.A) k-unit)
  method = D.lam formed (D.var same same) (back
    (R.forward (R.step (R.beta (R.stay _) R.star) R.stop)))

select : ∀ {a d} → D.Strict L a base → D.Strict L d base → D.Strict L (choose a d) base
select a d = D.app (D.app (ref S) a same) d same

long-checks : D.Strict L long base
long-checks = select (ref v) (select payload (ref w))

mask-checks : D.Strict L mask base
mask-checks = select (ref v) (select (ref v) (ref w))

-- Applying a template is simultaneous. A reference to S in the
-- target body denotes the target name and is never expanded again.
Template = KTm (Lift (Lift Slot))
Body = Public (extend (extend ar)) 0

closure : Template → KTm Slot
closure T = k-lam base (k-lam (C.up base) T)

install : Template → Sub Slot Slot
install T S = closure T
install T i = k-var i

allowed : ∀ {T} → Body T → Allowed ar (install T)
allowed p P = keep
allowed p v = keep
allowed p w = keep
allowed p S = replace refl p
allowed p z = keep
allowed p b = keep

typed : ∀ {T} → D.Strict L (closure T) selector → D.Typed L L (install T)
typed d {P} refl = ref P
typed d {v} refl = ref v
typed d {w} refl = ref w
typed d {S} refl = d
typed d {z} refl = ref z
typed d {b} refl = ref b

concealed : ∀ {T} → Body T → Erases T →
  subst (install T) long ≈ subst (install T) mask
concealed p e = Erase.hide {A = base} {C.up base} p e (k-var v) (k-var w) (hidden (k-var z))

delivered : ∀ {T} → Body T → Erases T → Presented ar (subst (install T) long)
delivered p e with forward (allowed p) visible
... | u , q , h = u , q , via (concealed p e) h

-- An arbitrary family of tests. This does not require finiteness or
-- the same omitted position across indices.
module Panel {I : Set} (test : I → Template) (valid : ∀ i → Body (test i))
  (missing : ∀ i → Erases (test i)) where
  all-agree : ∀ i → subst (install (test i)) long ≈ subst (install (test i)) mask
  all-agree i = concealed (valid i) (missing i)

  all-present : ∀ i → Presented ar (subst (install (test i)) long)
  all-present i = delivered (valid i) (missing i)

  fails : (∀ {t T} → D.Strict L t T →
    (∀ i → Presented ar (subst (install (test i)) t)) → Presented ar t) → K.Empty
  fails reflect with reflect long-checks all-present
  ... | u , h , eq = invisible h eq

-- Tests for the two formal positions need no decidable equality
-- on the permanent names, including in motives of arbitrary depth.
private
  Dec : Set → Set
  Dec X = X ⊎ (X → K.Empty)

  At : V → Set
  At i = ∀ j → Dec (i ≡ j)

  newest : At (bound {V})
  newest bound = inl refl
  newest (free _) = inr (λ ())

  older : ∀ {i : V} → At i → At (free i)
  older h bound = inr (λ ())
  older h (free j) with h j
  ... | inl refl = inl refl
  ... | inr miss = inr (λ { refl → miss refl })

  occurrence : ∀ {i : V} {α : V → Nat} {n t} → At i → Public α n t → Dec (Uses i t)
  occurrence h F.unit = inr (λ ())
  occurrence h F.star = inr (λ ())
  occurrence h F.level = inr (λ ())
  occurrence h (name j) with h j
  ... | inl refl = inl hit
  ... | inr miss = inr (λ { hit → miss refl })
  occurrence h (F.motive p) with occurrence (older h) p
  ... | inl u = inl (right (below u))
  ... | inr miss = inr (λ { (left ()) ; (right (below u)) → miss u })
  occurrence h (feed p q) with occurrence h p
  ... | inl u = inl (left u)
  ... | inr miss with occurrence h q
  ...   | inl u = inl (right u)
  ...   | inr skip = inr (λ { (left u) → miss u ; (right u) → skip u })

decide : ∀ {V : Set} {α : V → Nat} {T} →
  Public (extend (extend α)) 0 T → Both α T ⊎ Erases T
decide p with occurrence (older newest) p
... | inr miss = inr (inl miss)
... | inl u with occurrence newest p
...   | inr miss = inr (inr miss)
...   | inl v′ = inl (covers p u v′)

open import Agda.Builtin.Nat using (zero; suc)

data Index : Nat → Set where
  here : ∀ {n} → Index (suc n)
  there : ∀ {n} → Index n → Index (suc n)

private
  search : ∀ {n} (test : Index n → Template) (valid : ∀ i → Body (test i)) →
    Σ _ (λ i → Both ar (test i)) ⊎ (∀ i → Erases (test i))
  search {zero} test valid = inr (λ ())
  search {suc n} test valid with decide (valid here)
  ... | inl h = inl (here , h)
  ... | inr miss with search (test ∘ there) (λ i → valid (there i))
  ...   | inl (i , h) = inl (there i , h)
  ...   | inr tail = inr (λ { here → miss ; (there i) → tail i })

-- Constructive necessity. The search returns a single index covering
-- both arguments, even when their separate uses were initially known
-- only for different members of the panel.
module Finite {n : Nat} (test : Index n → Template) (valid : ∀ i → Body (test i)) where
  Reflects = ∀ {t T} → D.Strict L t T →
    (∀ i → Presented ar (subst (install (test i)) t)) → Presented ar t

  necessary : Reflects → Σ _ (λ i → Both ar (test i))
  necessary h with search test valid
  ... | inl ok = ok
  ... | inr miss with Panel.fails test valid miss h
  ...   | ()
