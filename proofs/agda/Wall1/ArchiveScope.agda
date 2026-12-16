{-# OPTIONS --safe --without-K #-}

module Wall1.ArchiveScope where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import LawV2.SelfContainmentGenerativity
  using (¬_; ⊥-elim; tt; _,_; cong; sym; trans; _≤_; z≤n; s≤s; ≤-refl; ≤-trans)
open import Wall1.TwoPins using (flip)
open import Wall1.RetainFour using (add; stop; prior)
open import Wall1.OrbitHistory using (xor)
open import Wall1.OrbitDebt using (summarize)
open import Wall1.OrbitControl using
  (Env; tabulate; computes; realize; observed; probe)
open import Wall1.OriginCallback using (Delayed)
open import Wall1.OrbitArchive using (Tree; leaf; split; ready)

-- Fix precisely the probe and the one extra g from OrbitControl.
-- Only the list of bindings varies. The decoder is OrbitArchive.ready's
-- own evaluator, including its behavior on short and surplus inputs.
size : List Bool → Nat
size [] = zero
size (_ ∷ xs) = suc (size xs)

bindings : ∀ xs → Env (size xs)
bindings [] = tt
bindings (b ∷ xs) = b , bindings xs

pack : List Bool → Σ Nat Env
pack xs = size xs , bindings xs

unpack : ∀ {n} → Env n → List Bool
unpack {zero} _ = []
unpack {suc n} (b , x) = b ∷ unpack x

private
  unpacked : ∀ xs → unpack (bindings xs) ≡ xs
  unpacked [] = refl
  unpacked (b ∷ xs) = cong (b ∷_) (unpacked xs)

readTree : Tree → List Bool → Bool
readTree t xs = Delayed.run (ready (size xs)) t (bindings xs , (probe , add stop))

-- At each arity one can archive the restriction of any predicate.
for-size : (List Bool → Bool) → Nat → Tree
for-size f n = Delayed.send (ready n) (realize (tabulate (λ x → f (unpack x))))

separate : ∀ f xs → readTree (for-size f (size xs)) xs ≡ f xs
separate f xs = trans (Delayed.law (ready (size xs)) (realize table)
                         (bindings xs , (probe , add stop)))
  (trans (observed table (bindings xs))
    (trans (computes row (bindings xs)) (cong f (unpacked xs))))
  where
  row : Env (size xs) → Bool
  row x = f (unpack x)
  table = tabulate row

-- A single stored tree has a more restrictive contract. Pad on the
-- right with false (left branch) when the list ends before the bound.
prefix : Nat → List Bool → List Bool
prefix zero xs = []
prefix (suc n) [] = false ∷ prefix n []
prefix (suc n) (b ∷ xs) = b ∷ prefix n xs

Bounded : (List Bool → Bool) → Set
Bounded f = Σ Nat (λ n → ∀ xs → f (prefix n xs) ≡ f xs)

Represented : (List Bool → Bool) → Set
Represented f = Σ Tree (λ t → ∀ xs → readTree t xs ≡ f xs)

private
  max : Nat → Nat → Nat
  max zero n = n
  max (suc m) zero = suc m
  max (suc m) (suc n) = suc (max m n)

  left : ∀ m n → m ≤ max m n
  left zero _ = z≤n
  left (suc m) zero = ≤-refl
  left (suc m) (suc n) = s≤s (left m n)

  right : ∀ m n → n ≤ max m n
  right zero n = ≤-refl
  right (suc m) zero = z≤n
  right (suc m) (suc n) = s≤s (right m n)

depth : Tree → Nat
depth (leaf _) = zero
depth (split l r) = suc (max (depth l) (depth r))

private
  constant : ∀ a xs → readTree (leaf a) xs ≡ readTree (leaf a) []
  constant a [] = refl
  constant a (b ∷ xs) = refl

limited : ∀ t n → depth t ≤ n → ∀ xs → readTree t (prefix n xs) ≡ readTree t xs
limited (leaf a) n _ xs = trans (constant a (prefix n xs)) (sym (constant a xs))
limited (split l r) (suc n) (s≤s p) [] =
  limited l n (≤-trans (left (depth l) (depth r)) p) []
limited (split l r) (suc n) (s≤s p) (false ∷ xs) =
  limited l n (≤-trans (left (depth l) (depth r)) p) xs
limited (split l r) (suc n) (s≤s p) (true ∷ xs) =
  limited r n (≤-trans (right (depth l) (depth r)) p) xs

necessary : ∀ f → Represented f → Bounded f
necessary f (t , law) = depth t , λ xs →
  trans (sym (law (prefix (depth t) xs))) (trans (limited t _ ≤-refl xs) (law xs))

-- Conversely, a prefix predicate can be compiled into a finite tree.
-- At the fixed probe, doing nothing or applying q before g supplies
-- exactly the two leaf values. No arity check is added to the decoder.
private
  bit : Bool → Tree
  bit false = leaf (summarize stop)
  bit true = leaf (summarize (prior stop))

  reads-bit : ∀ b xs → readTree (bit b) xs ≡ b
  reads-bit false xs = constant (summarize stop) xs
  reads-bit true xs = constant (summarize (prior stop)) xs

  build : Nat → (List Bool → Bool) → Tree
  build zero f = bit (f [])
  build (suc n) f = split (build n (λ xs → f (false ∷ xs)))
                           (build n (λ xs → f (true ∷ xs)))

  built : ∀ n f xs → readTree (build n f) xs ≡ f (prefix n xs)
  built zero f xs = reads-bit (f []) xs
  built (suc n) f [] = built n (λ ys → f (false ∷ ys)) []
  built (suc n) f (false ∷ xs) = built n (λ ys → f (false ∷ ys)) xs
  built (suc n) f (true ∷ xs) = built n (λ ys → f (true ∷ ys)) xs

sufficient : ∀ f → Bounded f → Represented f
sufficient f (n , law) = build n f , λ xs → trans (built n f xs) (law xs)

parity : List Bool → Bool
parity [] = false
parity (false ∷ xs) = parity xs
parity (true ∷ xs) = flip (parity xs)

at-each-size : ∀ xs → readTree (for-size parity (size xs)) xs ≡ parity xs
at-each-size = separate parity

-- Equal-length inputs differing just beyond the depth bound witness
-- the obstruction. Even restricting to long lists does not repair it.
private
  last : Nat → Bool → List Bool
  last zero b = b ∷ []
  last (suc n) b = false ∷ last n b

  above : ∀ n → prefix n (last n false) ≡ prefix n (last n true)
  above zero = refl
  above (suc n) = cong (false ∷_) (above n)

  odd : ∀ n b → parity (last n b) ≡ b
  odd zero false = refl
  odd zero true = refl
  odd (suc n) b = odd n b

  length-last : ∀ n b → size (last n b) ≡ suc n
  length-last zero b = refl
  length-last (suc n) b = cong suc (length-last n b)

  apart : ¬ (false ≡ true)
  apart ()

unbounded : ¬ Bounded parity
unbounded (n , law) = apart (trans (sym (result false))
  (trans (cong parity (above n)) (result true)))
  where
  result : ∀ b → parity (prefix n (last n b)) ≡ b
  result b = trans (law (last n b)) (odd n b)

no-parity : ∀ t → ¬ (∀ xs → readTree t xs ≡ parity xs)
no-parity t law = unbounded (necessary parity (t , law))

-- The optimal depth on length n alone is exactly n.
AtSize : Nat → Tree → Set
AtSize n t = ∀ xs → size xs ≡ n → readTree t xs ≡ parity xs

required-depth : ∀ n t → AtSize n t → n ≤ depth t
required-depth zero t law = z≤n
required-depth (suc n) (leaf a) law =
  ⊥-elim (apart (trans (sym (result false)) (result true)))
  where
  result : ∀ b → readTree (leaf a) [] ≡ b
  result b = trans (sym (constant a (last n b)))
    (trans (law (last n b) (length-last n b)) (odd n b))
required-depth (suc n) (split l r) law =
  s≤s (≤-trans (required-depth n l (λ xs e → law (false ∷ xs) (cong suc e)))
               (left (depth l) (depth r)))

private
  whole : ∀ xs → prefix (size xs) xs ≡ xs
  whole [] = refl
  whole (b ∷ xs) = cong (b ∷_) (whole xs)

  same-max : ∀ n → max n n ≡ n
  same-max zero = refl
  same-max (suc n) = cong suc (same-max n)

  height : ∀ n f → depth (build n f) ≡ n
  height zero f with f []
  ... | false = refl
  ... | true = refl
  height (suc n) f rewrite height n (λ xs → f (false ∷ xs))
                         | height n (λ xs → f (true ∷ xs)) | same-max n = refl

parity-tree : Nat → Tree
parity-tree n = build n parity

optimal : ∀ n → AtSize n (parity-tree n)
optimal .(size xs) xs refl = trans (built (size xs) parity xs) (cong parity (whole xs))

achieved-depth : ∀ n → depth (parity-tree n) ≡ n
achieved-depth n = height n parity

-- Changing the decoder changes the result. One running bit suffices
-- if it may consume the whole list, reusing its transition at each step.
accumulate : Bool → List Bool → Bool
accumulate b [] = b
accumulate b (false ∷ xs) = accumulate b xs
accumulate b (true ∷ xs) = accumulate (flip b) xs

invariant : ∀ b xs → accumulate b xs ≡ xor b (parity xs)
invariant false [] = refl
invariant true [] = refl
invariant b (false ∷ xs) = invariant b xs
invariant false (true ∷ xs) = invariant true xs
invariant true (true ∷ xs) = trans (invariant false xs) (twice (parity xs))
  where
  twice : ∀ b → b ≡ flip (flip b)
  twice false = refl
  twice true = refl

uniform : ∀ xs → accumulate false xs ≡ parity xs
uniform = invariant false
