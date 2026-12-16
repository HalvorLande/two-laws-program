{-# OPTIONS --safe --without-K #-}

-- An accepted proposal may owe only a new inhabitant of a dependent
-- fibre. This is weaker than identifying the proposed Unit result with
-- the old one, or preserving the very same evidence term.
module Wall1.ReturnCollision where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Agda.Builtin.Unit using (⊤; tt)
open import LawV2.SelfContainmentGenerativity using (¬_; cong; sym; trans)
open import Wall1.OpenNormalization hiding (cut; generic)
import Wall1.ContextualReceipt as C
import Wall1.ProbeBranch as B
import Wall1.SelectorReceiver as P
import Wall1.PointSyntax as U
import Wall1.SuffixSyntax as S
open import Wall1.ImageUnit using (unit-law)

private
  variable
    n m : Nat

-- Move x y denotes an available action in the open context Q,d:Q(x)
-- producing some term at Q(y). Index conversion and the forward move
-- from the point are charged to the old rules. Substitution includes
-- sending the one free Unit variable to any open expression.
record Actions : Set₁ where
  field
    Move : ∀ {n} → Term n → Term n → Set
    convert : ∀ {n} {x y : Term n} → x ≈ y → Move x y
    forward : ∀ {n} (x : Term n) → Move star x
    then-go : ∀ {n} {x y t : Term n} → Move x y → Move y t → Move x t
    pull : ∀ {n m} (σ : Sub n m) {x y} → Move x y → Move (sub σ x) (sub σ y)

reply : Sub 1 n → Body zero → Term n
reply σ b = P.terminal σ (C.prepare b)

-- Same concrete body, further change of the request. This equality
-- is literal on the outputs of the compiled plan.
reply-map : ∀ (σ : Sub 1 n) (τ : Sub n m) b →
            sub τ (reply σ b) ≡ reply (compose σ τ) b
reply-map σ τ b = trans (cong (sub τ) (P.commutes σ r))
  (trans (composes σ τ (P.symbolic r)) (sym (P.commutes (compose σ τ) r)))
  where r = C.prepare b

module Test (A : Actions) where
  open Actions A

  Return : Set
  Return = Move (z {zero}) star

  -- No assumption that the action computes to the input at the point.
  -- Only the honest point proposal and ONE direction of the collision
  -- are used. Arbitrary other accepted bodies may exist.
  module Check {D : Set} (save : Term 1 → D)
               (Accept : D → Body zero → Set) where
    Honest : Set
    Honest = ∀ p → Accept (save p) (C.code p)

    Fresh : Set
    Fresh = ∀ p b → Accept (save p) b →
            Move (sub C.fresh p) (reply C.fresh b)

    All : Set
    All = ∀ {n} (σ : Sub 1 n) p b → Accept (save p) b →
          Move (sub σ p) (reply σ b)

    forces : Honest → Fresh → save star ≡ save B.probe → Return
    forces honest fresh e = then-go (fresh B.probe (C.code star) accepted)
      (convert (C.correct {b = C.code {zero} star} {star} (C.issued star) C.fresh))
      where
      transport : ∀ {x y b} → x ≡ y → Accept x b → Accept y b
      transport refl h = h
      accepted = transport e (honest star)

  -- A single open action generalizes by substitution, even when the
  -- new expression contains fresh selector premises.
  restore : Return → (x : Term n) → Move x star
  restore r x = pull (C.at x) r

  adapt : Return → (x y : Term n) → Move x y
  adapt r x y = then-go (restore r x) (forward y)

  -- The acceptance record has no source information. This is NOT
  -- terminal answer verification. The independent context still
  -- supplies Q,x,d:Q(x) to the action, and y comes from the proposal.
  module EmptyRecord = Check (λ _ → tt) (λ _ _ → ⊤)

  free : EmptyRecord.Honest
  free _ = tt

  enough : Return → EmptyRecord.All
  enough r σ p b _ = adapt r (sub σ p) (reply σ b)

  back-again : EmptyRecord.All → Return
  back-again f = EmptyRecord.forces free (f C.fresh) refl

  -- No identity between arbitrary proof objects is assumed. When the
  -- action calculus respects substitution on these three constructions,
  -- pulling the uniform program is literally the program at the images.
  record Laws (r : Return) : Set where
    field
      cut : ∀ {n m} (σ : Sub n m) {x y t} (f : Move x y) (g : Move y t) →
        pull σ (then-go f g) ≡ then-go (pull σ f) (pull σ g)
      up : ∀ {n m} (σ : Sub n m) y →
        pull σ (forward y) ≡ forward (sub σ y)
      specialize : ∀ {n m} (σ : Sub n m) x →
        pull σ (restore r x) ≡ restore r (sub σ x)

  coherent : ∀ (r : Return) → Laws r → ∀ (τ : Sub n m) x y →
             pull τ (adapt r x y) ≡ adapt r (sub τ x) (sub τ y)
  coherent r h τ x y rewrite Laws.cut h τ (restore r x) (forward y)
    | Laws.specialize h τ x | Laws.up h τ y = refl

-- A direct realization at terminal contexts, with a single independent
-- payload variable. Allow arbitrary Unit motives of the SuffixSyntax
-- fragment. Neither a pre-existing point seed nor a negative occurrence
-- of Q is supplied.
module Direct where
  T = U.Tm ⊤

  term : Term zero → T
  term star = U.pt
  term z = U.v tt
  term (R a t) = U.rec (term a) (term t)

  eq : ∀ {x y : Term zero} → x ≈ y → term x U.≈ term y
  eq same = U.same
  eq (back p) = U.flip (eq p)
  eq (join p q) = U.chain (eq p) (eq q)
  eq (under p q) = U.both (eq p) (eq q)
  eq (beta a) = U.beta (term a)

  One : T → T → Set
  One x y = Σ (S.Expr ⊤ ⊤) (λ e → S.Check (λ _ → x) e y)

  cut : ∀ {x y t} → One x y → One y t → One x t
  cut {x} {y} {t} (e , a) (f , b) = S.sub U.v (λ _ → e) f ,
      S.conv (S.Sub.typing U.v (λ _ → e) {δ = λ _ → y} {δ′ = λ _ → x}
        (λ _ → S.conv a (U.flip (unit-law y))) b) (unit-law t)

  -- Even allow a different direct program at each terminal instance.
  -- The identity instance at the one-variable world is still required.
  Every : Term n → Term n → Set
  Every {n} x y = ∀ (σ : Sub n zero) → One (term (sub σ x)) (term (sub σ y))

  change : ∀ (σ : Sub n m) {x y} → Every x y → Every (sub σ x) (sub σ y)
  change σ {x} {y} f τ rewrite composes σ τ x | composes σ τ y = f (compose σ τ)

  direct : Actions
  Actions.Move direct = Every
  Actions.convert direct p σ = S.arg tt , S.conv (S.input tt) (eq (along σ p))
  Actions.forward direct t σ = S.call (U.v S.here) (S.arg tt) (term (sub σ t)) ,
                               S.use (U.v S.here) (term (sub σ t)) (S.input tt)
  Actions.then-go direct f g σ = cut (f σ) (g σ)
  Actions.pull direct = change

  module Probe = Test direct

  -- In this syntax every sole-input program actually computes to its
  -- source at the point. Even the weaker demand for any output fails.
  impossible : ¬ Probe.Return
  impossible r with r identity
  ... | e , valid with S.Variable.where-from (λ _ → U.v tt) tt tt U.same valid refl
  ... | ()

  no-empty : ¬ Probe.EmptyRecord.All
  no-empty f = impossible (Probe.back-again f)

-- Positive control. Add a return constructor to the action syntax.
-- The only use of a negative motive is in its interpretation below.
module WithReturn where
  data Program {n : Nat} : Term n → Term n → Set where
    cast : ∀ {x y} → x ≈ y → Program x y
    up : ∀ y → Program star y
    down : ∀ x → Program x star
    seq : ∀ {x y t} → Program x y → Program y t → Program x t

  shift : (σ : Sub n m) {x y : Term n} → Program x y → Program (sub σ x) (sub σ y)
  shift σ (cast p) = cast (along σ p)
  shift σ (up y) = up (sub σ y)
  shift σ (down x) = down (sub σ x)
  shift σ (seq f g) = seq (shift σ f) (shift σ g)

  actions : Actions
  Actions.Move actions = Program
  Actions.convert actions = cast
  Actions.forward actions = up
  Actions.then-go actions = seq
  Actions.pull actions = shift

  module Service = Test actions

  generic : Service.Return
  generic = down z

  all : Service.EmptyRecord.All
  all = Service.enough generic

  -- The same chosen return program specializes literally. No equality
  -- between arbitrary derivations of the generic action is needed.
  uniform : ∀ (σ : Sub n m) x y →
            shift σ (Service.adapt generic x y) ≡
            Service.adapt generic (sub σ x) (sub σ y)
  uniform = Service.coherent generic laws
    where
    laws : Service.Laws generic
    Service.Laws.cut laws σ f g = refl
    Service.Laws.up laws σ y = refl
    Service.Laws.specialize laws σ x = refl

  -- The original source still supplies the old evidence context.
  -- Admitting a crossed receipt proves only the existence of new
  -- evidence, even with literal stability of the adaptation program.
  crossed : Program (sub C.fresh B.probe) (reply C.fresh (C.code star))
  crossed = all C.fresh B.probe (C.code star) tt

  wrong : ¬ (reply C.fresh (C.code star) ≈ sub C.fresh B.probe)
  wrong h with sound (join (back
    (C.correct {b = C.code {zero} star} {star} (C.issued star) C.fresh)) h)
  ... | ()

  -- Interpret terminal programs in the marked-code model. The
  -- arrow family Q(t) → Q(*) allows Unit elimination on the identity.
  -- This is a sufficient implementation of down, without an inference
  -- that any particular public checker supplies it.
  import Wall1.PointTests as T
  module V = U.Display

  module Interpret (a : V.U) (Q : V.Family) where
    value : Term zero → V.U
    value t = V.run V.varying (λ _ → a) (Direct.term t)

    payload : Term zero → Set
    payload t = V.El (Q (value t))

    run : ∀ {x y} → Program x y → payload x → payload y
    run (cast p) d = transport (V.validates V.varying (λ _ → a) (Direct.eq p)) d
      where
      transport : ∀ {u v} → u ≡ v → V.El (Q u) → V.El (Q v)
      transport refl h = h
    run (up y) d = V.fill Q d (value y)
    run (down x) d = T.Arrows.back Q (value x) d
    run (seq f g) d = run g (run f d)

    at-point : ∀ d → run (Service.adapt generic star star) d ≡ d
    at-point d = refl

  -- At a nonpoint the uniform program may change the value, even
  -- when its source and target types are identical.
  module Example = Interpret V.i V.V
  different : ¬ (Example.run (Service.adapt generic z z) V.star ≡ V.star)
  different ()
