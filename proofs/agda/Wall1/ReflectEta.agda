{-# OPTIONS --safe --without-K #-}

-- What can be recovered from a slot at fresh formal arguments?
-- Raw stock conversion (beta and projections), including under binders.
-- No eta, computation at Unit, normalization or typing assumption.
module Wall1.ReflectEta where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import LawV2.GenericSubstitutionNaturality
open import Wall1.SpecializeDiamond
import Wall1.CompositionSyntax as C
import Wall1.ConsumerReplay as R
import Wall1.ConsumerSyntax as K

private variable
  V W : Set
  n : Nat
  f g : KTm V

-- The domain of each later argument may depend on all earlier arguments.
probe : (n : Nat) → KTm V → KTm (LiftN n V)
probe zero f = f
probe (suc n) f = probe n (k-app (C.up f) C.here)

close : (T : Tel V n) → KTm (LiftN n V) → KTm V
close tnil b = b
close (tcons A T) b = k-lam A (close T b)

-- No typing precondition on images or arguments. The result applies
-- in particular to typed assignments along a dependent telescope.
Args : Nat → Set → Set
Args zero W = ⊤
Args (suc n) W = Σ (KTm W) (λ _ → Args n W)

run : (n : Nat) → KTm W → Args n W → KTm W
run zero f tt = f
run (suc n) f (a , as) = run n (k-app f a) as

extend : Sub V W → KTm W → Sub (Lift V) W
extend σ a bound = a
extend σ a (free x) = σ x

fill : (n : Nat) → Sub V W → Args n W → Sub (LiftN n V) W
fill zero σ tt = σ
fill (suc n) σ (a , as) = fill n (extend σ a) as

instance-law : (n : Nat) (σ : Sub V W) (as : Args n W) (f : KTm V) →
  subst (fill n σ as) (probe n f) ≡ run n (subst σ f) as
instance-law zero σ tt f = refl
instance-law (suc n) σ (a , as) f
  rewrite instance-law n (extend σ a) as (k-app (C.up f) C.here)
        | subst-rename-fusion (extend σ a) free f = refl

specialize : (n : Nat) {f g : KTm V} → probe n f ≈ probe n g →
             (σ : Sub V W) (as : Args n W) →
             run n (subst σ f) as ≈ run n (subst σ g) as
specialize n {f} {g} h σ as = via (by-eq (sym (instance-law n σ as f)))
  (via (move (fill n σ as) h) (by-eq (instance-law n σ as g)))

-- Converse. One of those tests can retain all earlier variables and
-- supply pairwise fresh arguments. Restriction to closed instances
-- need not include this particular substitution.
wkN : (n : Nat) → V → LiftN n V
wkN zero x = x
wkN (suc n) x = wkN n (free x)

fresh : (n : Nat) → Args n (LiftN n V)
fresh zero = tt
fresh {V} (suc n) = k-var (wkN n (bound {V})) , fresh {Lift V} n

private
  fill-id : (n : Nat) {σ : Sub V (LiftN n V)} → σ ≗ (k-var ∘ wkN n) →
            fill n σ (fresh {V} n) ≗ id-sub
  fill-id zero h = h
  fill-id {V} (suc n) {σ} h = fill-id {Lift V} n
    {extend σ (k-var (wkN n (bound {V})))}
    (λ { bound → refl ; (free x) → h x })

fresh-law : (n : Nat) (f : KTm V) →
  run n (subst (k-var ∘ wkN n) f) (fresh {V} n) ≡ probe n f
fresh-law {V} n f = trans (sym (instance-law n (k-var ∘ wkN n) (fresh {V} n) f))
  (trans (subst-cong (fill-id {V} n {k-var ∘ wkN n} (λ _ → refl)) (probe n f)) (subst-id (probe n f)))

generic : (n : Nat) {f g : KTm V} →
          (∀ {W : Set} (σ : Sub V W) (as : Args n W) →
            run n (subst σ f) as ≈ run n (subst σ g) as) → probe n f ≈ probe n g
generic {V} n {f} {g} all = via (by-eq (sym (fresh-law n f)))
  (via (all (k-var ∘ wkN n) (fresh {V} n)) (by-eq (fresh-law n g)))

-- Even before quotienting, the two operations commute with changes to
-- earlier parameters and lift through dependent later declarations.
probe-map : (n : Nat) (σ : Sub V W) (f : KTm V) →
            subst (liftN-sub n σ) (probe n f) ≡ probe n (subst σ f)
probe-map zero σ f = refl
probe-map (suc n) σ f
  rewrite probe-map n (lift-sub σ) (k-app (C.up f) C.here) | C.under σ f = refl

close-map : (T : Tel V n) (σ : Sub V W) (b : KTm (LiftN n V)) →
            subst σ (close T b) ≡ close (subst-tel σ T) (subst (liftN-sub n σ) b)
close-map tnil σ b = refl
close-map (tcons A T) σ b = cong (k-lam _) (close-map T (lift-sub σ) b)

probe-cong : (n : Nat) {f g : KTm V} → f ≈ g → probe n f ≈ probe n g
probe-cong zero h = h
probe-cong (suc n) h = probe-cong n (respect (λ p → app (ren free p) var) h)

close-cong : (T : Tel V n) {a b : KTm (LiftN n V)} → a ≈ b → close T a ≈ close T b
close-cong tnil h = h
close-cong (tcons A T) h = respect (lam (stay A)) (close-cong T h)

-- A fresh call opens any actual abstraction, including a body with
-- additional internal binders and arbitrary occurrences of the slots.
open-close : (T : Tel V n) (b : KTm (LiftN n V)) → probe n (close T b) ≈ b
open-close tnil b = same
open-close (tcons {n} A T) b = via (probe-cong n first-step) (open-close T b)
  where
  first-step : k-app (C.up (k-lam A (close T b))) C.here ≈ close T b
  first-step = via (forward (step (embed K.beta) stop)) (by-eq (R.cancel (close T b)))

-- If a public body agrees at the generic call, its closure is a
-- representative for every saturated use, and the body is unique
-- up to conversion. No conclusion yet about a bare function image.
represents : (T : Tel V n) {f : KTm V} {b : KTm (LiftN n V)} → probe n f ≈ b →
             (σ : Sub V W) (as : Args n W) →
             run n (subst σ f) as ≈ run n (subst σ (close T b)) as
represents {n = n} T {b = b} h = specialize n (via h (back (open-close T b)))

reflect-close : (T : Tel V n) {a b : KTm (LiftN n V)} → close T a ≈ close T b → a ≈ b
reflect-close {n = n} T {a} {b} h = via (back (open-close T a))
  (via (probe-cong n h) (open-close T b))

-- Pointwise reconstruction fails as a claim about the function itself
-- precisely when one cannot expose the required lambda prefix. Each
-- annotation must match after conversion, including dependent domains.
data Prefix {V : Set} : ∀ {n} → Tel V n → KTm V → Set where
  finish : ∀ {b} → Prefix tnil b
  next : ∀ {n A B} {T : Tel (Lift V) n} {b} → B ≈ A → Prefix T b → Prefix (tcons A T) (k-lam B b)

expose : ∀ {T : Tel V n} {f : KTm V} → Prefix T f → Σ _ (λ b → f ≈ close T b)
expose finish = _ , same
expose (next {A = A} {b = b} h k) with expose k
... | a , e = a , via (respect (λ p → lam p (stay b)) h) (respect (lam (stay A)) e)

private
  reduce-prefix : ∀ {T : Tel V n} {f g : KTm V} → Prefix T f → f ⇒ g → Prefix T g
  reduce-prefix finish p = finish
  reduce-prefix (next h k) (lam d e) =
    next (via (back (forward (step d stop))) h) (reduce-prefix k e)

  keep : ∀ {T : Tel V n} {f g : KTm V} → Prefix T f → f ↠ g → Prefix T g
  keep h stop = h
  keep h (step p ps) = keep (reduce-prefix h p) ps

  full : (T : Tel V n) (b : KTm (LiftN n V)) → Prefix T (close T b)
  full tnil b = finish
  full (tcons A T) b = next same (full T b)

Exposes : Tel V n → KTm V → Set
Exposes T f = Σ _ (λ g → Σ (f ↠ g) (λ _ → Prefix T g))

necessary : (T : Tel V n) {f : KTm V} {b : KTm (LiftN n V)} →
            f ≈ close T b → Exposes T f
necessary T {b = b} (meet g p q) = g , p , keep (full T b) q

exact : (T : Tel V n) {f : KTm V} {b : KTm (LiftN n V)} → probe n f ≈ b →
        Exposes T f → f ≈ close T b
exact {n = n} T h (g , p , k) with expose k
... | a , e = via eq (close-cong T (via (back (open-close T a))
  (via (back (probe-cong n eq)) h)))
  where eq = via (forward p) e

-- A given normal form suffices to read the criterion. No assumption
-- that every untyped term has a normal form is used in either direction.
inspect : ∀ {T : Tel V n} {f g : KTm V} → f ≈ g → Normal g → Exposes T f → Prefix T g
inspect {T = T} h n (u , p , k) with via (back h) (forward p)
... | meet v l r rewrite R.stays n (to-stock l) = keep k r

-- At positive arity a neutral slot is a witness to the gap even when
-- every call under every later substitution has a public expansion.
neutral : ∀ (x : V) A (T : Tel (Lift V) n) (b : KTm (LiftN (suc n) V)) →
          k-var x ≈ close (tcons A T) b → K.Empty
neutral x A T b h with inspect same (λ ()) (necessary (tcons A T) h)
... | ()
