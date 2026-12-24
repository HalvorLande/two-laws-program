{-# OPTIONS --safe --without-K #-}

-- What is behind three sentences of the laws of Sprint 5 (Sprint 6, turn 17).
-- Of the first, one half follows from the other clauses. The second is not
-- needed. The third does not follow: `carry` takes for granted that those who
-- meet have come from somewhere (turn 18). So it stays a clause.
--
--   1. told.   What is open can be found out by somebody. A rule that gives
--              the same whatever there was before would forbid that.
--   2. fit.    A viewpoint that always says the opposite is only another
--              name. It tells apart just what the others tell apart.
--   3. carry.  If everything always stayed where it is, those who meet
--              would never have been apart.
--
-- The core of the arguments only. That the words of the laws mean what the
-- premises here say is argued on the page.
module Opus.S6_FewerClauses where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.SelfContainmentGenerativity
  using (⊥; ⊥-elim; ¬_; _×_; _,_; _⊎_; inl; inr; cong; sym; trans)

not : Bool → Bool
not true  = false
not false = true

twice : ∀ b → not (not b) ≡ b
twice true  = refl
twice false = refl

decide : (x y : Bool) → (x ≡ y) ⊎ ¬ (x ≡ y)
decide true  true  = inl refl
decide true  false = inr λ ()
decide false true  = inr λ ()
decide false false = inl refl

data Fin : Nat → Set where
  first : ∀ {n} → Fin (suc n)
  next  : ∀ {n} → Fin n → Fin (suc n)

-- Go through all viewpoints: they all find the same, or one finds a difference.
search : ∀ n (p q : Fin n → Bool) →
         (∀ v → p v ≡ q v) ⊎ Σ (Fin n) (λ v → ¬ (p v ≡ q v))
search zero p q = inl λ ()
search (suc n) p q with decide (p first) (q first) | search n (λ v → p (next v)) (λ v → q (next v))
... | inr d | _ = inr (first , d)
... | inl _ | inr (v , d) = inr (next v , d)
... | inl e | inl es = inl λ { first → e ; (next v) → es v }

-- 1. TOLD
-- `has v a` is what viewpoint v has afterwards, if the alternative a came.
-- Clause 1a: what no viewpoint can tell apart is the same.
module Told {Alternative : Set} (n : Nat) (has : Fin n → Alternative → Bool)
            (same : ∀ {a b} → (∀ v → has v a ≡ has v b) → a ≡ b) where

  -- Two alternatives that are not the same: somebody has one answer or the
  -- other, according to which of them came.
  somebody-finds-out : ∀ {a b} → ¬ (a ≡ b) → Σ (Fin n) (λ v → ¬ (has v a ≡ has v b))
  somebody-finds-out {a} {b} open' with search n (λ v → has v a) (λ v → has v b)
  ... | inl all  = ⊥-elim (open' (same all))
  ... | inr some = some

  -- A rule that gives the same whatever there was before leaves nothing open.
  constant-leaves-nothing-open : (∀ v a b → has v a ≡ has v b) → ∀ a b → a ≡ b
  constant-leaves-nothing-open c a b = same (λ v → c v a b)

-- 2. FIT
-- The liar says `not` of what the honest one says.
liar-is-a-name : {A : Set} (honest : A → Bool) → ∀ a → not (not (honest a)) ≡ honest a
liar-is-a-name honest a = twice (honest a)

liar-tells-as-much : {A : Set} (honest : A → Bool) → ∀ a b →
  not (honest a) ≡ not (honest b) → honest a ≡ honest b
liar-tells-as-much honest a b e =
  trans (sym (twice (honest a))) (trans (cong not e) (twice (honest b)))

-- 3. CARRY
Still : {Moment Place : Set} → (Moment → Place) → Set
Still {Moment} at = (s t : Moment) → at s ≡ at t

all-still-never-meet : {Moment Place : Set} (one other : Moment → Place) →
  Still one → Still other → ∀ s t → one t ≡ other t → one s ≡ other s
all-still-never-meet one other still still' s t together =
  trans (still s t) (trans together (still' t s))

-- Together now, and apart before: they are not the same viewpoint, though
-- place and moment are the same now.
passing-is-a-difference : {Moment Place : Set} (one other : Moment → Place) →
  ∀ s → ¬ (one s ≡ other s) → ¬ (one ≡ other)
passing-is-a-difference one other s apart e = apart (cong (λ at → at s) e)
