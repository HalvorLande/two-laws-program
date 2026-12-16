{-# OPTIONS --safe --without-K #-}

module Wall1.BehaveFrame where

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.GenericSubstitutionNaturality
import Wall1.ConsumerSyntax as K
open import Wall1.ProjectStep
import Wall1.ProjectOld as O
open O using (Old)
import Wall1.ProjectPaths as P
import Wall1.RepresentStrip as L
import Wall1.ProjectSub as U
open import Wall1.CompositionSyntax using (here; up; cut; one; under; drop)
import Wall1.TransportJoin as J
open J using (_≈_)
import Wall1.TransportCongruence as G
open import Wall1.ReflectBackend using (_×_)
open import Wall1.BehavePoint using (Stable; Must; delay; constant)

private variable
  V W Z : Set
  a b c d f g i j r s t u v w x y z A B : KTm V

import Wall1.BehavePoint as D
open import LawV2.SelfContainmentGenerativity using (_⊎_; inl; inr)

-- Surround one pending call by any sequence of function
-- eliminations and pair projections. Its arguments are arbitrary.
data Wait {V : Set} : KTm V → KTm V → Set where
  reader : ∀ {r t} → Stable r → Wait (R r t) t
  elim : ∀ {r p m} → Stable r → Wait (K.use p m r) m
  app : ∀ {f g x} → Wait f g → Wait (k-app f x) (k-app g x)
  first : ∀ {t u} → Wait t u → Wait (k-fst t) (k-fst u)
  second : ∀ {t u} → Wait t u → Wait (k-snd t) (k-snd u)

fire : Wait t u → Steps t u
fire (reader h) = D.reach (h done)
fire (elim h) = append (inside ap₂ (h done)) (once compute)
fire (app p) = inside ap₁ (fire p)
fire (first p) = inside pr₁ (fire p)
fire (second p) = inside pr₂ (fire p)

-- Before the head fires, each step is either mirrored by the
-- payload, absorbed by the wait, or lands in the payload's cone.
private
  Move : KTm V → KTm V → Set
  Move u x = Steps u x ⊎ (Σ _ λ y → Steps u y × Wait x y)

  lift : ∀ {f : KTm V → KTm V} →
    (∀ {a b} → Step a b → Step (f a) (f b)) →
    (∀ {a b} → Wait a b → Wait (f a) (f b)) →
    ∀ {u x} → Move u x → Move (f u) (f x)
  lift h k (inl p) = inl (inside h p)
  lift h k (inr (_ , p , q)) = inr (_ , inside h p , k q)

  move : Wait t u → Step t x → Move u x
  move (reader h) reset = inl done
  move (reader h) read = inl (D.collapse (h done))
  move (reader h) (ap₁ (ap₁ ()))
  move (reader h) (ap₁ (ap₂ p)) = inr (_ , done , reader (D.later h (once p)))
  move (reader h) (ap₂ p) = inr (_ , once p , reader h)
  move (elim h) compute = inl done
  move (elim h) (ap₁ (ap₁ (ap₁ ())))
  move (elim h) (ap₁ (ap₁ (ap₂ _))) = inr (_ , done , elim h)
  move (elim h) (ap₁ (ap₂ p)) = inr (_ , once p , elim h)
  move (elim h) (ap₂ p) = inr (_ , done , elim (D.later h (once p)))
  move (app ()) beta
  move (app (app (app ()))) compute
  move (app (app ())) reset
  move (app (app ())) read
  move (app p) (ap₁ e) = lift ap₁ app (move p e)
  move (app p) (ap₂ e) = inr (_ , once (ap₂ e) , app p)
  move (first ()) fstβ
  move (second ()) sndβ
  move (first p) (pr₁ e) = lift pr₁ first (move p e)
  move (second p) (pr₂ e) = lift pr₂ second (move p e)

cofinal : Wait t u → Steps t x → Join x u
cofinal h done = forward (fire h)
cofinal h (more e p) with move h e
... | inl q = back (forward (append q p))
... | inr (_ , q , k) with cofinal k p
...   | join _ l r = join _ l (append q r)

must : Wait t u → Must u a → Must t a
must h k p with cofinal h p
... | join _ l r = append l (k r)

-- The unrestricted payload need not itself be certified.
backward : Wait t u → Must t a → Must u a
backward h p = D.later p (fire h)
