{-# OPTIONS --safe --without-K #-}

module Wall1.FlatTransport where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.SelfContainmentGenerativity
  using (⊥; ⊥-elim; ¬_; ⊤; tt; _×_; _,_; _⊎_; inl; inr; cong; sym; trans; subst
        ; _≤_; z≤n; s≤s; ≤-refl; ≤-trans; _<_; Fin; fzero; fsuc; fin-inj-le)

open import Wall1.FlatHistory
open import Wall1.FlatSelection
open import Wall1.Marginal using (Gain; Dominates; _⊑_)
open import LawV2.SelfContainmentGenerativity using (Iso)
open Iso

-- A rooted, ordered, directed edge label has two *roles*.
-- Storage names for the roles can change, including by reversal
-- if the key is transported too. The cursors pick positions by
-- order, never by the spelling of a memory address.
record Tag (A : Set) : Set where
  constructor tag
  field front seen value : A

word : ∀ {A B : Set} → (A → B) → List A → List B
word f [] = []
word f (x ∷ xs) = f x ∷ word f xs

module Presentation {A : Set} (key : Iso Bool A) where
  encode = to key
  decode = from key

  back : ∀ h → word decode (word encode h) ≡ h
  back [] = refl
  back (x ∷ xs) rewrite from-to key x | back xs = refl

  put : Seal → Tag A
  put (seal t u x) = tag (encode t) (encode u) (encode x)

  get : Tag A → Seal
  get (tag t u x) = seal (decode t) (decode u) (decode x)

  cancel : ∀ a → get (put a) ≡ a
  cancel (seal t u x) rewrite from-to key t | from-to key u | from-to key x = refl

  cover : ∀ a → put (get a) ≡ a
  cover (tag t u x) rewrite to-from key t | to-from key u | to-from key x = refl

  recover : ∀ as → word get (word put as) ≡ as
  recover [] = refl
  recover (x ∷ xs) rewrite cancel x | recover xs = refl

  -- No test of an encoded bit uses the old sentinel's spelling.
  peek : List A → A
  peek [] = encode false
  peek (x ∷ _) = x

  here : ∀ h → peek (word encode h) ≡ encode (head h)
  here [] = refl
  here (_ ∷ _) = refl

  commute : ∀ h c x →
    tag (peek (word encode h)) (peek (word encode c)) (encode x)
      ≡ put (issue (state h c) x)
  commute h c x rewrite here h | here c = refl

  invariant : ∀ h p as →
    Stage.Eligible (load (word decode (word encode h))) p (word get (word put as)) ≡
    Stage.Eligible (load h) p as
  invariant h p as rewrite back h | recover as = refl

  integrate-back : ∀ h as →
    integrate (load (word decode (word encode h))) (word get (word put as)) ≡
    integrate (load h) as
  integrate-back h as rewrite back h | recover as = refl

-- Robustness to a larger menu. In any enlarged test universe,
-- a strict rival of the write must also pay for its exclusive
-- frontier test. Assume every such offer costs at least the write,
-- and at equal or lower cost adds at most its tests. Other offers
-- may have arbitrary gain, including higher operations.
module Enlarge {Q X : Set} (delta : X → Q → Set) (cost : X → Nat)
               (write : X) (port : Q) (opens : delta write port)
               (floor : ∀ y → delta y port → cost write ≤ cost y)
               (tight : ∀ y → delta y port → cost y ≤ cost write → delta y ⊑ delta write) where
  unbeatable : ∀ y → ¬ (Dominates (delta y) (delta write) (cost y) (cost write))
  unbeatable y ((inc , le) , no) =
    no (tight y (inc port opens) le , floor y (inc port opens))

  -- The same price assumption is not innocuous. An extra service
  -- at the same price, covering every gain, defeats the old write.
  defeated : ∀ y → delta write ⊑ delta y → cost y ≤ cost write →
             (q : Q) → delta y q → ¬ (delta write q) → ⊥
  defeated y inc le q h absent = unbeatable y
    ((inc , le) , λ { (rev , _) → absent (rev q h) })
