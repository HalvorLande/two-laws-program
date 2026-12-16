{-# OPTIONS --safe --without-K #-}

module Wall1.ForkExtension where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.GenericSubstitutionNaturality
open import Wall1.SpecializeDiamond
import Wall1.ConsumerSyntax as K
import Wall1.CompositionSyntax as C
import Wall1.SpecializeInert as I
open import Wall1.ForkTree
open import Wall1.ForkFactor using (Slot; P; m; Factor; assign; construct; invert)
import Wall1.ForkLift as L

-- Before closing a fresh variable u, a client sees P(t(u)).
-- Which response at P(u) would make even this one square commute?
X = KTm (Lift Slot)

query : Tree → X
query t = k-app (k-var (free P)) (pat t)

at : Tree → X → X
at t = subst (swap t)

-- P(t(u)) is literally the result of reindexing the generic query.
special : ∀ t → at t (query hole) ≡ query t
special t = refl

Liftable : Tree → Tree → Set
Liftable t s = Σ X (λ g → at t g ≈ query s)

-- Any generic response suffices for the obstruction. It need not be
-- the value of a homomorphism, or even a term with a normal form.
required : ∀ t s → Liftable t s → Builds t s
required t s (g , e) with L.pull-many {σ = swap t} (quiet t) g (L.to-normal n e)
  where
  n : Normal (query s)
  n (K.ap₁ ())
  n (K.ap₂ q) = I.inert-normal (inert s) q
... | (v , _ , h) = image-body t s P v h

supply : ∀ {t s} → Builds t s → Liftable t s
supply {t} h with extract h
... | (c , refl) = query c , by-eq (cong (k-app (k-var (free P)))
    (trans (subst-eval (swap t) c (k-var bound)) (compose c t (k-var bound))))

-- Demand one equation at the fresh query, plus success on its
-- special case. The reader is otherwise an arbitrary function.
record OneSquare (t s : Tree) (f : X → X) : Set where
  constructor square
  field
    hit : f (query t) ≈ query s
    commutes : at t (f (query hole)) ≈ f (at t (query hole))

obstruction : ∀ {t s f} → OneSquare t s f → Factor t s
obstruction {t} {s} {f} (square h k) = construct
  (required t s (f (query hole) , via k h))

-- Conversely a factor supplies a reader that commutes on every
-- term with every tree substitution at the fresh variable.
reader : Sub Slot Slot → X → X
reader σ = subst (lift-sub σ)

private
  unaffected : (a : Tree) (x : KTm Slot) → at a (C.up x) ≡ C.up x
  unaffected a x = trans (subst-rename-fusion (swap a) free x)
    (trans (sym (subst-rename-fusion id-sub free x)) (subst-id _))

  square-law : (a : Tree) (σ : Sub Slot Slot) →
               (swap a ∘s lift-sub σ) ≗ (lift-sub σ ∘s swap a)
  square-law a σ bound = sym (subst-eval (lift-sub σ) a (k-var bound))
  square-law a σ (free x) = unaffected a (σ x)

natural : (a : Tree) (σ : Sub Slot Slot) (x : X) →
          at a (reader σ x) ≡ reader σ (at a x)
natural a σ x = trans (subst-comp (swap a) (lift-sub σ) x)
  (trans (subst-cong (square-law a σ) x) (sym (subst-comp (lift-sub σ) (swap a) x)))

private
  answer : ∀ t s (σ : Sub Slot Slot) →
    subst σ (assign t P) ≈ assign s P → reader σ (query t) ≈ query s
  answer t s σ e = forward (L.body (L.to-normal (F.clean P s) e))
    where import Wall1.ForkFactor as F

extend : ∀ {t s} → Factor t s → Σ (Sub Slot Slot) (λ σ → OneSquare t s (reader σ))
extend {t} {s} (σ , h) = σ , square (answer t s σ (h P)) (by-eq (natural t σ (query hole)))

-- Does the obstruction already occur on inputs a client receives?
-- Include every forward reduct of every lifted source term, so that
-- all normal representatives and all intermediate stages are covered.
open import Wall1.ForkSyntax using (Live; recover-open; recover-open-reduct)

Delivered : Tree → X → Set
Delivered t z = Σ X (λ x → reader (assign t) x ↠ z)

private
  beta-query : ∀ t → reader (assign t) (query hole) ↠ query t
  beta-query t = step (beta (stay _) var) (eq-path (cancel (query t)))
    where
    eq-path : ∀ {a b : X} → a ≡ b → a ↠ b
    eq-path refl = stop

    cancel : (x : X) → C.cut (k-var bound) (rename (lift-ren free) x) ≡ x
    cancel x = trans (subst-rename-fusion (C.one (k-var bound)) (lift-ren free) x)
      (trans (subst-cong {σ₂ = id-sub} (λ { bound → refl ; (free i) → refl }) x)
             (subst-id x))

  close : ∀ {x y z : X} → x ≡ y → y ↠ z → x ↠ z
  close refl r = r

restrict : ∀ {t x z} (a : Tree) → reader (assign t) x ↠ z →
           reader (assign t) (at a x) ↠ at a z
restrict {t} {x} a h = close (sym (natural a (assign t) x))
  (under {f = at a} (plug {σ = swap a} {τ = swap a} (λ i → stay (swap a i))) h)

closed-domain : ∀ {t z} a → Delivered t z → Delivered t (at a z)
closed-domain {t} a (x , h) = at a x , restrict {t} {x} a h

module OnImage {t : Tree} (d : Live t) (s : Tree) where
  decode : X → X
  decode = recover-open d s

  hits : decode (query t) ≈ query s
  hits = via (recover-open-reduct d s (query hole) (query t) (beta-query t))
             (forward (beta-query s))

  -- Neither the source nor the reduction path is an input to decode.
  commutes : ∀ a z → Delivered t z → at a (decode z) ≈ decode (at a z)
  commutes a z (x , h) =
    via (move (swap a) (recover-open-reduct d s x z h))
      (via (by-eq (natural a (assign s) x))
           (back (recover-open-reduct d s (at a x) (at a z) (restrict {t} {x} a h))))

  -- If P(u) itself were available, the same decoder would already
  -- satisfy the required square. This rules out even a convertible
  -- source, since P(u) is normal.
  outside : (Factor t s → K.Empty) → (x : X) → reader (assign t) x ≈ query hole → K.Empty
  outside no x e = no (obstruction {f = decode}
    (square hits (commutes t (query hole) (x , L.to-normal n e))))
    where
    n : Normal (query hole)
    n (K.ap₁ ())
    n (K.ap₂ ())

-- Concrete separation. Even the existence of some other reader on
-- all queries cannot follow from the service on this closed domain.
module Counterexample where
  open import Wall1.ForkSyntax using (right; root)

  t = fork point hole
  module D = OnImage {t = t} (right root) hole

  initial : Delivered t (query t)
  initial = query hole , beta-query t

  run : D.decode (query t) ≈ query hole
  run = D.hits

  all-restrictions : ∀ a z → Delivered t z → at a (D.decode z) ≈ D.decode (at a z)
  all-restrictions = D.commutes

  private
    no : Factor t hole → K.Empty
    no h with invert h
    ... | ()

  missing : (x : X) → reader (assign t) x ≈ query hole → K.Empty
  missing = D.outside no

  no-extension : ∀ f → OneSquare t hole f → K.Empty
  no-extension f e = no (obstruction e)
