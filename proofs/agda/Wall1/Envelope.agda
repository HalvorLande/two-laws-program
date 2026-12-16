{-# OPTIONS --safe --without-K #-}

-- Decide existence of an arbitrary unary context around a fixed
-- input. The algorithm recurses on the requested term, never on a
-- bound for the size of the unknown context.
module Wall1.Envelope where

open import Agda.Builtin.Equality using (_≡_; refl)
open import LawV2.SelfContainmentGenerativity using
  (_⊎_; inl; inr; _×_; _,_; ¬_; ⊥; ⊥-elim; sym)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Wall1.OpenNormalization
open import Wall1.TerminalRecovery using (U; _[_])
open import Wall1.DirectedEvidence using
  (_↝_; cast; then-do; forward; map-R; _⊑_; skip; keep; prune; realize; Dec)
import Wall1.DirectedEvidence as D

private
  variable
    a b v w : U

Embed : U → U → Set
Embed v w = Σ U λ a → v ↝ a [ w ]

direct : v ↝ w → Embed v w
direct h = z , h

combine : Embed a w → Embed b w → Embed (R a b) w
combine (p , l) (q , r) = R p q , map-R l r

-- The base can always be reached by dropping its outer right child.
project : Embed (R a b) w → Embed a w
project {a} {b} (u , h) = u , then-do (cast (back (beta a)))
  (then-do (map-R (cast same) (forward b)) h)

-- The variable cannot descend through a right child. Every layer
-- around a copy of w must contract or be skipped into its base.
atom : ∀ w → Embed z w → z ↝ w
atom w (p , h) = realize z w (walk p (prune h))
  where
  base : ∀ (p q : U) → z ⊑ contract p q → z ⊑ p
  base p star k = k
  base p z (skip k) = k
  base p (R _ _) (skip k) = k

  walk : ∀ p → z ⊑ nf (p [ w ]) → z ⊑ nf w
  walk star ()
  walk z h = h
  walk (R p q) h = walk p (base (nf (p [ w ])) (nf (q [ w ])) h)

negative : ¬ Embed z (R star z)
negative e with prune (atom (R star z) e)
... | skip ()

private
  -- A surviving source recursor either fits into the base or
  -- matches the outer recursor and splits into its two children.
  layer : ∀ p q → R a b ⊑ contract p q →
          (R a b ⊑ p) ⊎ ((a ⊑ p) × (b ⊑ q))
  layer p star k = inl k
  layer p z (skip k) = inl k
  layer p z (keep l r) = inr (l , r)
  layer p (R _ _) (skip k) = inl k
  layer p (R _ _) (keep l r) = inr (l , r)

  visible : ∀ (a b : U) → ¬ (b ↝ star) → nf (R a b) ≡ R (nf a) (nf b)
  visible a b live with nf b in eq
  ... | star = ⊥-elim (live (cast (complete b star eq)))
  ... | z = refl
  ... | R _ _ = refl

  change-source : a ≡ b → a ⊑ v → b ⊑ v
  change-source refl h = h

  inspect : ∀ a b w → ¬ (b ↝ star) → Embed (R a b) w →
            (R a b ↝ w) ⊎ (Embed a w × Embed b w)
  inspect a b w live (u , h) = walk u (change-source shape (prune h))
    where
    shape = visible a b live

    walk : ∀ u → R (nf a) (nf b) ⊑ nf (u [ w ]) →
           (R a b ↝ w) ⊎ (Embed a w × Embed b w)
    walk star ()
    walk z e = inl (realize (R a b) w (change-source (sym shape) e))
    walk (R p q) e with layer (nf (p [ w ])) (nf (q [ w ])) e
    ... | inl k = walk p k
    ... | inr (l , r) = inr ((p , realize a (p [ w ]) l) , (q , realize b (q [ w ]) r))

-- This dichotomy also covers raw source redexes. If b contracts
-- to the point, the whole witness already works for the base a.
split : ∀ a b w → Embed (R a b) w → (R a b ↝ w) ⊎ (Embed a w × Embed b w)
split a b w h with D.decide b star
... | inr live = inspect a b w live h
... | inl k = inr (project h , (star , k))

decide : ∀ v w → Dec (Embed v w)
decide star w = inl (star , cast same)
decide z w with D.decide z w
... | inl e = inl (direct e)
... | inr no = inr (λ h → no (atom w h))
decide (R a b) w with D.decide (R a b) w
... | inl e = inl (direct e)
... | inr no with decide a w
...   | inr left = inr (λ h → left (project h))
...   | inl l with decide b w
...     | inl r = inl (combine l r)
...     | inr right = inr λ e → reject (split a b w e)
  where
  reject : (R a b ↝ w) ⊎ (Embed a w × Embed b w) → ⊥
  reject (inl h) = no h
  reject (inr (_ , r)) = right r
