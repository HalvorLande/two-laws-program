{-# OPTIONS --safe --without-K #-}

module Wall1.FunIndexClosedCalls where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.GenericSubstitutionNaturality
open import Wall1.TransportJoin using (_≈_; same; back; via; forward)
open import Wall1.TransportCongruence using (apps; move; by-eq)
open import Wall1.FunIndexClosedSyntax
open import Wall1.FunIndexClosedHead using (beta)
open import Wall1.FunIndexClosedSound using (module Interpret)
open import Wall1.FunIndexClosed
import Wall1.CompositionSyntax as C
import Wall1.ConsumerSyntax as K

private variable
  V I J : Set

infixr 8 _⇒_
_⇒_ : KTm V → KTm V → KTm V
X ⇒ Y = k-pi X (C.up Y)

Reader Binary : KTm (Name I)
Reader = A ⇒ k-unit-ty
Binary = A ⇒ A ⇒ A

call : KTm V → KTm V → KTm V → KTm V
call f x y = k-app (k-app f x) y

-- A fresh label can be discharged by *any* operand, with no
-- requirement on its shape or typing. P and the old labels can be
-- changed simultaneously. This also handles dependent later uses.
fill : Sub (Name I) V → KTm V → Sub (Name (Lift I)) V
fill σ x P = σ P
fill σ x (atom bound) = x
fill σ x (atom (free i)) = σ (atom i)

value : Sub (Name I) V → KTm V → KTm V → Lift (Lift I) → KTm V
value σ x y i = fill (fill σ x) y (atom i)

private
  perform : ∀ {B f x : KTm (Name I)} → At.Elem I f (A ⇒ B) → At.Elem I x A →
            At.Elem I (k-app f x) B
  perform {B = B} {x = x} f g = At.change _ (by-eq (C.drop x B)) (At.app _ f g)

  weaken : ∀ (f : I → J) (B : KTm (Name I)) →
           subst (send f) (A ⇒ B) ≡ (A ⇒ subst (send f) B)
  weaken f B rewrite C.under (send f) B = refl

  fuse : ∀ (σ : Sub (Name I) V) x f →
         subst (fill σ x) (subst (send free) f) ≡ subst σ f
  fuse σ x f = trans (subst-comp (fill σ x) (send free) f)
                     (subst-cong (λ { P → refl ; (atom _) → refl }) f)

  raise : I → Lift (Lift I)
  raise i = free (free i)

  fuse₂ : ∀ (σ : Sub (Name I) V) x y f →
          subst (fill (fill σ x) y) (subst (send raise) f) ≡ subst σ f
  fuse₂ σ x y f = trans (subst-comp (fill (fill σ x) y) (send raise) f)
                          (subst-cong (λ { P → refl ; (atom _) → refl }) f)

-- f itself can be an arbitrary higher-order computation. This is
-- pointwise equality at saturated calls, with no eta rule.
module Unary {I : Set} {f : KTm (Name I)} (h : Der prefix f Reader) where
  private
    module R = At (Lift I)
    raised : R.Elem (subst (send free) f) Reader
    raised = R.change (by-eq (weaken free k-unit-ty))
      (Interpret.sound _ h (environment free))

    exposed : k-app (subst (send free) f) (label bound) ≈ k-unit
    exposed = R.view (R.unit same)
      (perform {B = k-unit-ty} raised (_ , R.fibre same , bound , same))

  result : ∀ (σ : Sub (Name I) V) x → k-app (subst σ f) x ≈ k-unit
  result σ x = via (apps (by-eq (sym (fuse σ x f))) same) (move (fill σ x) exposed)

  steps : ∀ (σ : Sub (Name I) V) x → K.Steps K.plus-compute (k-app (subst σ f) x) k-unit
  steps σ x = Wall1.TransportCongruence.to-normal (λ ()) (result σ x)

module Selector {I : Set} {f : KTm (Name I)} (h : Der prefix f Binary) where
  private
    module R = At (Lift (Lift I))

    raised : R.Elem (subst (send raise) f) Binary
    raised = R.change (by-eq (trans (weaken raise (A ⇒ A))
      (cong (A ⇒_) (weaken raise A)))) (Interpret.sound _ h (environment raise))

    exposed : R.Payload (call (subst (send raise) f) (label (free bound)) (label bound))
    exposed = R.view (R.fibre same) (perform {B = A}
      (perform {B = A ⇒ A} raised (_ , R.fibre same , free bound , same))
      (_ , R.fibre same , bound , same))

  choice : Lift (Lift I)
  choice = fst exposed

  chosen : call (subst (send raise) f) (label (free bound)) (label bound) ≈ label choice
  chosen = snd exposed

  result : ∀ (σ : Sub (Name I) V) x y → call (subst σ f) x y ≈ value σ x y choice
  result σ x y = via (apps (apps (by-eq (sym (fuse₂ σ x y f))) same) same)
    (move (fill (fill σ x) y) (snd exposed))

-- One pair works against the whole collection of implementations.
-- The two data arguments may be arbitrary, including the hidden leaf.
wrap : KTm V → KTm V → KTm V → KTm V → KTm V
wrap f v w a = call f v (call f a w)

private
  collapse : ∀ (σ : Sub (Name I) V) (f : KTm V) i →
    (∀ x y → call f x y ≈ value σ x y i) →
    ∀ v w a b → wrap f v w a ≈ wrap f v w b
  collapse σ f bound p v w a b =
    apps same (via (p a w) (back (p b w)))
  collapse σ f (free bound) p v w a b =
    via (p v _) (back (p v _))
  collapse σ f (free (free i)) p v w a b =
    via (p v _) (back (p v _))

concealed : ∀ {F : KTm (Name I)} → Der prefix F Binary → ∀ (σ : Sub (Name I) V) v w a b →
  wrap (subst σ F) v w a ≈ wrap (subst σ F) v w b
concealed {F = f} h σ = collapse σ (subst σ f) (Selector.choice h) (Selector.result h σ)

-- Call equivalence ranges over every substitution and every later
-- pair of operands. A single generic evaluation is complete for it.
module Tests (I : Set) where
  Tm = KTm (Name I)

  Equal : Tm → Tm → Set₁
  Equal f g = ∀ {V : Set} (σ : Sub (Name I) V) x y →
              call (subst σ f) x y ≈ call (subst σ g) x y

  sample : Tm → KTm (Name (Lift (Lift I)))
  sample f = call (subst (send raise) f) (label (free bound)) (label bound)

  reads : ∀ {f : Tm} (d : Der prefix f Binary) → sample f ≈ label (Selector.choice d)
  reads d = Selector.chosen d

  distinguish : ∀ {f g : Tm} (h : Der prefix f Binary) (k : Der prefix g Binary) →
                sample f ≈ sample g → Selector.choice h ≡ Selector.choice k
  distinguish h k e = Answers.separate _ (via (back (reads h)) (via e (reads k)))

  complete : ∀ {f g : Tm} (h : Der prefix f Binary) (k : Der prefix g Binary) →
             Selector.choice h ≡ Selector.choice k → Equal f g
  complete h k e σ x y = via (Selector.result h σ x y)
    (via (by-eq (cong (value σ x y) e)) (back (Selector.result k σ x y)))

  generic : ∀ {f g : Tm} → Der prefix f Binary → Der prefix g Binary →
            sample f ≈ sample g → Equal f g
  generic h k e = complete h k (distinguish h k e)

  necessary : ∀ {f g : Tm} (h : Der prefix f Binary) (k : Der prefix g Binary) →
              Equal f g → Selector.choice h ≡ Selector.choice k
  necessary h k e = distinguish h k (e (send raise) _ _)

  -- All choices are realized by ordinary object lambdas.
  pick : Lift (Lift I) → KTm (Lift (Lift (Name I)))
  pick bound = k-var bound
  pick (free bound) = k-var (free bound)
  pick (free (free i)) = C.up (C.up (label i))

  code : Lift (Lift I) → Tm
  code i = k-lam A (k-lam (C.up A) (pick i))

  private
    open import Wall1.SpecializeDiamond using () renaming (same to s)
    body : ∀ i → Der ((prefix ▻ A) ▻ C.up A) (pick i) (C.up (C.up A))
    body bound = var s
    body (free bound) = var (_ , s , s)
    body (free (free i)) = var (_ , (_ , available , s) , s)

  checks : ∀ i → Der prefix (code i) Binary
  checks i = lam (at point) (lam (at point) (body i))

  computes : ∀ i → sample (code i) ≈ label i
  computes bound = via (apps beta same) beta
  computes (free bound) = via (apps beta same) beta
  computes (free (free i)) = via (apps beta same) beta

  onto : ∀ i → Selector.choice (checks i) ≡ i
  onto i = Answers.separate _ (via (back (reads (checks i))) (computes i))

  factor : ∀ {f : Tm} (h : Der prefix f Binary) → Equal f (code (Selector.choice h))
  factor h = complete h (checks (Selector.choice h)) (sym (onto (Selector.choice h)))
