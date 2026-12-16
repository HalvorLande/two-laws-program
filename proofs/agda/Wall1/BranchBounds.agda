{-# OPTIONS --safe --without-K #-}

module Wall1.BranchBounds where

-- Exact worst case and connection to all previously classified direct
-- sections. The parameter n below counts calls in addition to the first.
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst)
open import LawV2.SelfContainmentGenerativity using
  (Fin; fzero; fsuc; _≤_; z≤n; s≤s; ≤-refl; ≤-trans; cong; sym; trans; ¬_)
open import LawV2.WeakeningMarginalProvenance using (≤-add-right; +-comm; +-zero-right; ¬suc≤self)
open import Wall1.UnitFactors using (Form; pt; up; Live; eye; pad; form; combine; reflect)
open import Wall1.ReplyGrammar using (Ready; hit; more; Based; begin; push)
open import Wall1.OpenNormalization using (star; _≈_)
open import Wall1.ObservedProgram using (run)
open import Wall1.UseSection using (Section; forced)
open import Wall1.BranchPivot
open import Wall1.BranchWords hiding (layout; exact)
open import Wall1.BranchPlan using (module Menu)
open import Wall1.BranchSearch using (add-mono)

private variable
  l r n k : Nat
  x : Live
  w : Word

-- Every direct program gives a real word with a distinguished z.
row : Section → Word
row h = spine (form (run h star))

base : ∀ {a} → Ready a → Based a
base (hit p) = push eye p
base (more b p) = push b (base p)

reproduces : (h : Section) → write (row h) ≈ run h star
reproduces h = reflect {x = write (row h)} {y = run h star} (rebuild (base (forced h)))

pointed : ∀ {a} → Ready a → Σ Word λ u → Σ Word λ v → spine a ≡ v ++ (eye ∷ u)
pointed (hit {a} p) = spine a , [] , step a eye
pointed (more {a} b p) with pointed p
... | u , v , h = u , (b ∷ v) , trans (step a b) (cong (b ∷_) h)

-- Bounding each side by n is enough for every valid row of length
-- at most suc n. This includes rows with arbitrarily complicated letters.
record Bounded (n : Nat) : Set where
  constructor entry
  field
    prewords postwords : Word
    short : len postwords + len prewords ≤ n

  word : Word
  word = postwords ++ (eye ∷ prewords)
open Bounded public

bounded : (h : Section) → len (row h) ≤ suc n →
          Σ (Bounded n) λ d → word d ≡ row h
bounded {n} h small with pointed (forced h)
... | a , b , e = entry a b bound , sym e
  where
  bound : len b + len a ≤ n
  bound = peel (trans (cong len e) (trans (lengths b (eye ∷ a)) (plus b))) small
    where
    plus : ∀ v → len v + suc (len a) ≡ suc (len v + len a)
    plus [] = refl
    plus (_ ∷ v) = cong suc (plus v)
    peel : ∀ {i j k} → i ≡ suc j → i ≤ suc k → j ≤ k
    peel refl (s≤s p) = p

room : (d : Bounded n) → Fits n n (word d)
room (entry a b short) = fit a b (≤-trans left-side short)
                                    (≤-trans (≤-add-right _ _) short) refl
  where
  left-side : len a ≤ len b + len a
  left-side rewrite +-comm (len b) (len a) = ≤-add-right _ _

repeat : Live → Nat → Word
repeat x zero = []
repeat x (suc n) = x ∷ repeat x n

count : (x : Live) (n : Nat) → len (repeat x n) ≡ n
count x zero = refl
count x (suc n) = cong suc (count x n)

-- Two rows suffice for the worst case. Each has just one possible pivot.
other : Live
other = pad eye

first last : (n : Nat) → Bounded n
first n = entry [] (repeat other n) bound
  where
  bound : len (repeat other n) + 0 ≤ n
  bound rewrite count other n | +-zero-right n = ≤-refl
last n = entry (repeat other n) [] bound
  where
  bound : len (repeat other n) ≤ n
  bound rewrite count other n = ≤-refl

tails : ∀ {a b : Live} {v w : Word} → (a ∷ v) ≡ (b ∷ w) → v ≡ w
tails refl = refl

absent : (n : Nat) → ¬ Fits l r (repeat other n)
absent zero (fit a [] p q ())
absent zero (fit a (_ ∷ _) p q ())
absent (suc n) (fit a [] p q ())
absent (suc n) (fit a (b ∷ u) p (s≤s q) e) = absent n (fit a u p q (tails e))

forces-left : (n : Nat) → Fits l r (word (last n)) → n ≤ l
forces-left n (fit .(repeat other n) [] p q refl) rewrite count other n = p
forces-left n (fit a (b ∷ u) p (s≤s q) e) with absent n (fit a u p q (tails e))
... | ()

forces-right : (n : Nat) → Fits l r (word (first n)) → n ≤ r
forces-right zero p = z≤n
forces-right (suc n) (fit a [] p q ())
forces-right (suc n) (fit a (b ∷ u) p (s≤s q) e) = s≤s (forces-right n (fit a u p q (tails e)))

-- Even if each row may choose arbitrary contextual auxiliary operations.
opposites : (n : Nat) → Fits l r (word (first n)) → Fits l r (word (last n)) →
            n + suc n ≤ r + suc l
opposites n f g = add-mono (forces-right n f) (s≤s (forces-left n g))

module All (n : Nat) where
  open Menu (Bounded n) word

  common : Layout
  common = layout n n room

  exact : slots (Realization.program (compile common)) ≡ n + suc n
  exact = upper common

  least : (d : Realization) → n + suc n ≤ slots (Realization.program d)
  least d rewrite lower d = opposites n (get (first n)) (get (last n))
    where get = Layout.within (extract d)

length-limit : Fits l r w → len w ≤ r + suc l
length-limit (fit a b p q refl) rewrite lengths b (eye ∷ a) = add-mono q (s≤s p)

-- In the earlier unary alphabet the only nonpoint letter is z.
-- There is then no need to reserve slots on both sides.
module Powers (n : Nat) where
  I = Σ Nat (λ i → i ≤ n)
  target : I → Word
  target (i , _) = eye ∷ repeat eye i

  open Menu I target

  common : Layout
  common = layout n zero fits
    where
    fits : ∀ d → Fits n zero (target d)
    fits (i , h) = fit (repeat eye i) [] bound z≤n refl
      where
      bound : len (repeat eye i) ≤ n
      bound rewrite count eye i = h

  exact : slots (Realization.program (compile common)) ≡ suc n
  exact = upper common

  least : (d : Realization) → suc n ≤ slots (Realization.program d)
  least d rewrite lower d = bound
    where
    bound : suc n ≤ price (extract d)
    bound with length-limit (Layout.within (extract d) (n , ≤-refl))
    ... | h rewrite count eye n = h

module Unbounded where
  open Menu Nat (λ i → eye ∷ repeat eye i)

  impossible : ¬ Realization
  impossible d = ¬suc≤self (bound (price (extract d)))
    where
    bound : ∀ i → suc i ≤ price (extract d)
    bound i with length-limit (Layout.within (extract d) i)
    ... | h rewrite count eye i = h
