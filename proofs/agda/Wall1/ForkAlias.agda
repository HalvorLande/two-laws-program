{-# OPTIONS --safe --without-K #-}

module Wall1.ForkAlias where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.GenericSubstitutionNaturality
open import Wall1.SpecializeDiamond hiding (first; second)
import Wall1.ConsumerSyntax as K
import Wall1.CompositionSyntax as C
import Wall1.SpecializeInert as I
open import Wall1.ForkExtension using (query)
open import Wall1.ForkTree
open import Wall1.ForkFactor using (Slot; P; m)


-- A stricter interface. Further maps can change P and only the
-- normalized open query is delivered. A fresh v : P(t(u)) can
-- serve as the method for the constant assignment. It also lets
-- the two requests live over one extended target context.
Y = KTm (Lift (Lift Slot))

keep : Sub (Lift Slot) (Lift (Lift Slot))
keep i = k-var (free i)

shown : Tree → Y
shown t = C.up (query t)

freeze : Tree → Sub (Lift Slot) (Lift (Lift Slot))
freeze t (free P) = k-lam k-unit-ty (C.up (shown t))
freeze t (free m) = k-var bound
freeze t bound = keep bound

first : (t : Tree) → subst keep (query t) ≡ shown t
first t = trans (sym (subst-rename-fusion id-sub free (query t))) (subst-id _)

second : (t s : Tree) → subst (freeze t) (query s) ≈ shown t
second t s = via (forward (step (beta (stay _) (stay _)) stop)) (by-eq (C.drop (subst (freeze t) (pat s)) (shown t)))

-- The same input is valid for both paths. A single common response
-- must then satisfy both expected answers.
record Answers (t s : Tree) (z : Y) : Set where
  constructor answers
  field
    plain : z ≈ subst keep (query s)
    constant : z ≈ subst (freeze t) (query s)

private
  normal : ∀ t → Normal (query t)
  normal t (K.ap₁ ())
  normal t (K.ap₂ p) = I.inert-normal (inert t) p

  reflect : ∀ s t → shown s ≈ shown t → s ≡ t
  reflect s t e = faithful s t (arg (unique (normal s) (normal t) exposed))
    where
    exposed = via (by-eq (sym (C.drop k-unit (query s))))
      (via (move (C.one k-unit) e) (by-eq (C.drop k-unit (query t))))
    arg : ∀ {a b f g : KTm (Lift Slot)} → k-app f a ≡ k-app g b → a ≡ b
    arg refl = refl

rigid : ∀ t s z → Answers t s z → t ≡ s
rigid t s z (answers p q) = reflect t s
  (via (back (second t s)) (via (back q) (via p (by-eq (first s)))))

identity : ∀ t → Answers t t (shown t)
identity t = answers (back (by-eq (first t))) (back (second t t))
