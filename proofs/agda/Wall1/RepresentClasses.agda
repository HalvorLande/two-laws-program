{-# OPTIONS --safe --without-K #-}

module Wall1.RepresentClasses where

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.GenericSubstitutionNaturality
import Wall1.ConsumerSyntax as K
open import Wall1.ProjectStep
import Wall1.ProjectOld as O
open O using (Old)
import Wall1.ProjectGraph as Q
import Wall1.TransportJoin as J
open J using (_≈_)
import Wall1.TransportCongruence as G
open import Wall1.ReflectBackend using (_×_)

private variable
  V W Z : Set
  s B : KTm V

import Wall1.RepresentClosure as R
import Wall1.RepresentStrip as L
import Wall1.RepresentDependent as D
import Wall1.RepresentDependentAnswers as C
import Wall1.FunIndexClosedCalls as F
open import Wall1.FunIndexClosed using (Name; atom; A; prefix; send; label)
open import Wall1.RepresentSyntax using (identity)
open import Wall1.ProjectSub using (along)
import Wall1.FunIndexClosedSyntax as T

-- A representative derivation at an old result type has a
-- structurally certified presentation at that same type.
present : ∀ {Γ} → Old B → R.Der Γ s B → Σ _ λ u → Σ (s ≈ u) λ _ → D.Der Γ u B
present h (R.der (R.via e p) q d) =
  _ , e , D.der p (identity h) (T.conv d (R.unique q (R.base (identity h))))

module Prefix (I : Set) where
  Term = KTm (Name I)
  module Y = C.Answers I
  module S = C.Selectors I
  module B = F.Tests I
  private variable
    t u f g : Term

  -- The passage to a certified presentation does not require
  -- reducing into a chosen normal form, even at higher types.
  origin : R.Der prefix t A → I
  origin d = Y.origin (snd (snd (present (tt , tt) d)))

  payload : (d : R.Der prefix t A) → Steps t (label (origin d))
  payload d with present (tt , tt) d
  ... | _ , e , p with L.left (J.back e) (forward (Y.result p))
  ... | join _ l done = l
  ... | join _ l (more () _)

  later : (d : R.Der prefix t A) (σ : Sub (Name I) V) →
          Steps (subst σ t) (σ (atom (origin d)))
  later d σ = along σ (payload d)

  exact : (p : R.Der prefix t A) (q : R.Der prefix u A) → Join t u → origin p ≡ origin q
  exact p q e with present (tt , tt) p | present (tt , tt) q
  ... | _ , h , l | _ , k , m = Y.necessary l m (L.change h k e)

  private
    raise : I → Lift (Lift I)
    raise i = free (free i)

    plain : Old (F.Binary {I})
    plain = (tt , tt) , (tt , tt) , tt , tt

    sample : f ≈ g → B.sample f ≈ B.sample g
    sample e = G.apps (G.apps (G.move (send raise) e) J.same) J.same

  choose : R.Der prefix f F.Binary → Lift (Lift I)
  choose d = S.choice (snd (snd (present plain d)))

  generic : (d : R.Der prefix f F.Binary) → Steps (B.sample f) (label (choose d))
  generic d with present plain d
  ... | _ , e , p with L.left (J.back (sample e)) (forward (S.result p))
  ... | join _ l done = l
  ... | join _ l (more () _)

  private
    fuse : (σ : Sub (Name I) V) (x y : KTm V) (f : Term) →
           subst (F.fill (F.fill σ x) y) (subst (send raise) f) ≡ subst σ f
    fuse σ x y f = trans (subst-comp (F.fill (F.fill σ x) y) (send raise) f)
      (subst-cong (λ { Wall1.FunIndexClosed.P → refl ; (atom _) → refl }) f)

  call : (d : R.Der prefix f F.Binary) (σ : Sub (Name I) V) (x y : KTm V) →
         Steps (F.call (subst σ f) x y) (F.value σ x y (choose d))
  call {f = f} d σ x y = cast (fuse σ x y f)
    (along (F.fill (F.fill σ x) y) (generic d))
    where
    cast : ∀ {a b} → a ≡ b → Steps (F.call a x y) (F.value σ x y (choose d)) →
             Steps (F.call b x y) (F.value σ x y (choose d))
    cast refl p = p

  test : (p : R.Der prefix f F.Binary) (q : R.Der prefix g F.Binary) →
         Join (B.sample f) (B.sample g) → choose p ≡ choose q
  test p q e with present plain p | present plain q
  ... | _ , h , l | _ , k , m = S.distinguish l m (L.change (sample h) (sample k) e)

  sufficient : (p : R.Der prefix f F.Binary) (q : R.Der prefix g F.Binary) →
               choose p ≡ choose q → S.Equal f g
  sufficient p q e σ x y = join _ (call p σ x y) (cast e (call q σ x y))
    where
    cast : ∀ {a b} {t : KTm _} → a ≡ b → Steps t (F.value σ x y b) → Steps t (F.value σ x y a)
    cast refl h = h
