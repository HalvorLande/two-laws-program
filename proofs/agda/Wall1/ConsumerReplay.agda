{-# OPTIONS --safe --without-K #-}

module Wall1.ConsumerReplay where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.GenericSubstitutionNaturality
open import Wall1.ConsumerSyntax
module D = Access direct
module W = Access wrapped

private
  variable V Z : Set
           i : Theory

-- Lambda insertion commutes with every simultaneous substitution.
natural : (σ : Sub V Z) (p : KTm V) →
  subst σ (expand p) ≡ expand (subst σ p)
natural σ p = cong (λ f → k-lam k-unit-ty (k-app f (k-var bound)))
  (trans (subst-rename-fusion (lift-sub σ) free p)
         (sym (rename-subst-fusion free σ p)))

-- A *general body* in the extended context, including further binders.
-- In the inner redex the weakened body is instantiated by the new bound
-- variable. The composite weakening and contraction is the identity.
cancel : (b : KTm (Lift V)) →
  subst (one (k-var bound)) (rename (lift-ren free) b) ≡ b
cancel {V} b = trans (subst-rename-fusion (one (k-var bound)) (lift-ren free) b)
                     (trans (subst-cong pointwise b) (subst-id b))
  where
  pointwise : (one (k-var bound) ∘ lift-ren (free {V})) ≗ id-sub
  pointwise bound = refl
  pointwise (free x) = refl

absorb : (b : KTm (Lift V)) →
  Step i (expand (k-lam k-unit-ty b)) (k-lam k-unit-ty b)
absorb {i = i} b = lam₂ (move (cancel b) beta)
  where
  move : ∀ {a c} → a ≡ c →
         Step i (k-app (rename free (k-lam k-unit-ty b)) (k-var bound)) a →
         Step i (k-app (rename free (k-lam k-unit-ty b)) (k-var bound)) c
  move refl s = s

-- Reindex the entire use along the wrapper, not just its type.
compiled : KTm V → KTm V → KTm V → KTm V
compiled p = use (expand p)

specialize : (σ : Sub V Z) (p m x : KTm V) →
  subst σ (compiled p m x) ≡ compiled (subst σ p) (subst σ m) (subst σ x)
specialize σ p m x = cong (λ f → use f (subst σ m) (subst σ x)) (natural σ p)

explicit : (b : KTm (Lift V)) (m x : KTm V) →
  Step i (compiled (k-lam k-unit-ty b) m x) (use (k-lam k-unit-ty b) m x)
explicit b m x = ap₁ (ap₁ (ap₂ (absorb b)))

idempotent : (p m x : KTm V) →
  Step i (compiled (expand p) m x) (compiled p m x)
idempotent p = explicit (k-app (rename free p) (k-var bound))

-- A wrapped-only producer can hit exactly the permitted motive shapes,
-- when the three input terms are themselves available. The negative
-- implication does not require any availability assumption.
required : {p m x : KTm V} → W.Reaches i (use p m x) → Permit wrapped p
required r with W.necessary r
... | W.app a _ = impossible (W.no-section a)
  where impossible : ∀ {A : Set} → Empty → A
        impossible ()
... | W.call h _ _ _ = h

available : {p m x : KTm V} → W.OK p → W.OK m → W.OK x →
  Permit wrapped p → W.Reaches i (use p m x)
available a b c h = W.sufficient (W.call h a b c)

wrapped-call : {p m x : KTm V} → W.OK p → W.OK m → W.OK x →
  W.OK (compiled p m x)
wrapped-call a b c = W.call body (W.lam W.unitTy (W.app (W.rename-ok free a) W.var)) b c

-- Direct answers include a handle-free open body. Any substitutions for
-- P,m,x give the section's literal reply. A lambda is needed only for
-- packaging the action back up. No eta is used in either assertion.
data Slot : Set where family method input observer : Slot

template : KTm Slot
template = use (k-var family) (k-var method) (k-var input)

allowed : D.OK template
allowed = D.call (any refl) D.var D.var D.var

instantiate : (σ : Sub Slot V) →
  subst σ template ≡ k-app (section (σ family) (σ method)) (σ input)
instantiate σ = refl

package : {p m : KTm V} → D.OK p → D.OK m → D.OK (expand (section p m))
package = D.capture (any refl)

-- Neutral tests. Use literal normal targets, so any implementation
-- compared by a common reduct must reduce to that very target.
Normal : Theory → KTm V → Set
Normal i t = ∀ {a} → Step i t a → Empty

stays : {t a : KTm V} → Normal i t → Steps i t a → t ≡ a
stays n done = refl
stays n (more s _) with n s
... | ()

Join : Theory → KTm V → KTm V → Set
Join {V} i a b = Σ (KTm V) (λ t → Σ (Steps i a t) (λ _ → Steps i b t))

same-target : {q : Mode} {a t : KTm V} → Access.OK q a → Normal i t →
  Join i a t → Access.Reaches q i t
same-target h n (b , ss , ts) with stays n ts
... | refl = _ , h , ss

filler : KTm Slot
filler = section (k-var family) (k-var method)

frozen : KTm Slot → KTm Slot
-- The fourth variable is assigned a suitable domain in each test.
-- The section reader and the reply reader have different telescopes.
frozen = k-app (k-var observer)

fixed-section : Normal i filler
fixed-section (ap₁ (ap₁ ()))
fixed-section (ap₁ (ap₂ ()))
fixed-section (ap₂ ())

fixed-call : Normal i template
fixed-call (ap₁ s) = fixed-section s
fixed-call (ap₂ ())

fixed-reader : {t : KTm Slot} → Normal i t → Normal i (frozen t)
fixed-reader h (ap₁ ())
fixed-reader h (ap₂ s) = h s

no-generic : {a : KTm Slot} → W.OK a → Join i a template → Empty
no-generic h j with required (same-target h fixed-call j)
... | any ()

no-generic-reader : {a : KTm Slot} → W.OK a → Join i a (frozen template) → Empty
no-generic-reader h j with W.necessary (same-target h (fixed-reader fixed-call) j)
... | W.app _ c with required (W.sufficient {i = stock} c)
...   | any ()

module Both (q : Mode) where
  open Access q
  no-original : {a : KTm Slot} → OK a → Join i a filler → Empty
  no-original h j = no-section (necessary (same-target h fixed-section j))

  no-reader : {a : KTm Slot} → OK a → Join i a (frozen filler) → Empty
  no-reader h j = no-value-client (same-target h (fixed-reader fixed-section) j)
