{-# OPTIONS --safe --without-K #-}

-- Minimum height of a false positive for the tree grammar tested in
-- coverage.mjs. Rows record which inputs survive at each selector,
-- uniformly at all its occurrences. This is a theorem of that grammar.
module Wall1.CoverDepth where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import LawV2.SelfContainmentGenerativity using
  (⊤; tt; ⊥; ⊥-elim; ¬_; _×_; _,_; _⊎_; inl; inr;
   _≤_; _<_; z≤n; s≤s; ≤-refl; ≤-trans; cong; trans; sym;
   Fin; fzero; fsuc; fsuc-inj; Injective; fin-inj-le)

private variable
  S I A : Set
  d m n k : Nat

data Side : Set where left right : Side

data Position (S : Set) : Set where
  at : S → Side → Position S

Row : Set → Set₁
Row S = Position S → Set

full : Row S
full _ = ⊤

-- H is an exposed hidden call, v is any visible leaf. The optional
-- constant-motive E node always retains both children.
data Tree (S : Set) : Set where
  H v : Tree S
  E : Tree S → Tree S → Tree S
  select : S → Tree S → Tree S → Tree S

data Seen {S : Set} (r : Row S) : Tree S → Set where
  hit : Seen r H
  method : ∀ {a b} → Seen r a → Seen r (E a b)
  index : ∀ {a b} → Seen r b → Seen r (E a b)
  first : ∀ {s a b} → r (at s left) → Seen r a → Seen r (select s a b)
  second : ∀ {s a b} → r (at s right) → Seen r b → Seen r (select s a b)

max : Nat → Nat → Nat
max zero n = n
max (suc m) zero = suc m
max (suc m) (suc n) = suc (max m n)

height : Tree S → Nat
height H = 0
height v = 0
height (E a b) = suc (max (height a) (height b))
height (select _ a b) = suc (max (height a) (height b))

size : List A → Nat
size [] = 0
size (_ ∷ xs) = suc (size xs)

Covers : Row S → List (Position S) → Set
Covers r [] = ⊤
Covers r (p ∷ ps) = r p × Covers r ps

private
  upper-l : ∀ m n → m ≤ max m n
  upper-l zero n = z≤n
  upper-l (suc m) zero = ≤-refl
  upper-l (suc m) (suc n) = s≤s (upper-l m n)

  upper-r : ∀ m n → n ≤ max m n
  upper-r zero n = ≤-refl
  upper-r (suc m) zero = z≤n
  upper-r (suc m) (suc n) = s≤s (upper-r m n)

  grow : n ≤ suc n
  grow {zero} = z≤n
  grow {suc n} = s≤s grow

  zero-r : ∀ n → max n 0 ≡ n
  zero-r zero = refl
  zero-r (suc n) = refl

-- Choose any one hidden leaf. Traversing E costs height but imposes
-- no condition on a row. Repeated selector positions can be kept.
path : ∀ {t : Tree S} → Seen full t → List (Position S)
path hit = []
path (method q) = path q
path (index q) = path q
path (first {s} _ q) = at s left ∷ path q
path (second {s} _ q) = at s right ∷ path q

short : ∀ {t : Tree S} (q : Seen full t) → size (path q) ≤ height t
short hit = z≤n
short (method {a} {b} q) = ≤-trans (short q) (≤-trans (upper-l (height a) (height b)) grow)
short (index {a} {b} q) = ≤-trans (short q) (≤-trans (upper-r (height a) (height b)) grow)
short (first {a = a} {b} _ q) = s≤s (≤-trans (short q) (upper-l (height a) (height b)))
short (second {a = a} {b} _ q) = s≤s (≤-trans (short q) (upper-r (height a) (height b)))

follow : ∀ {t : Tree S} {r} (q : Seen full t) → Covers r (path q) → Seen r t
follow hit _ = hit
follow (method q) c = method (follow q c)
follow (index q) c = index (follow q c)
follow (first _ q) (a , c) = first a (follow q c)
follow (second _ q) (a , c) = second a (follow q c)

-- Conversely build a tree with exactly one H. Its path has no
-- uncharged nodes. All siblings of that path are visible.
chain : List (Position S) → Tree S
chain [] = H
chain (at s left ∷ ps) = select s (chain ps) v
chain (at s right ∷ ps) = select s v (chain ps)

exact : ∀ (ps : List (Position S)) → height (chain ps) ≡ size ps
exact [] = refl
exact (at s left ∷ ps) = cong suc (trans (zero-r (height (chain ps))) (exact ps))
exact (at s right ∷ ps) = cong suc (exact ps)

enter : ∀ {r : Row S} ps → Covers r ps → Seen r (chain ps)
enter [] _ = hit
enter (at _ left ∷ ps) (a , c) = first a (enter ps c)
enter (at _ right ∷ ps) (a , c) = second a (enter ps c)

read : ∀ {r : Row S} ps → Seen r (chain ps) → Covers r ps
read [] hit = tt
read (at _ left ∷ ps) (first a q) = a , read ps q
read (at _ left ∷ ps) (second _ ())
read (at _ right ∷ ps) (first _ ())
read (at _ right ∷ ps) (second a q) = a , read ps q

all : ∀ (ps : List (Position S)) → Covers full ps
all [] = tt
all (_ ∷ ps) = tt , all ps

module Panel {S I : Set} (rows : I → Row S) where
  Failure : Nat → Set
  Failure d = Σ (Tree S) (λ t → (height t ≤ d) × Seen full t × (∀ i → ¬ Seen (rows i) t))

  Gap : Nat → Set
  Gap d = Σ (List (Position S)) (λ ps → (size ps ≤ d) × (∀ i → ¬ Covers (rows i) ps))

  extract : Failure d → Gap d
  extract (_ , b , q , miss) = path q , ≤-trans (short q) b , λ i c → miss i (follow q c)

  construct : Gap d → Failure d
  construct (ps , b , miss) = chain ps , bound , enter ps (all ps) , λ i q → miss i (read ps q)
    where
    bound : height (chain ps) ≤ _
    bound rewrite exact ps = b

  -- The same minimum in both directions without a search for it.
  Least : (Nat → Set) → Nat → Set
  Least Q d = Q d × (∀ {e} → Q e → d ≤ e)

  minimum-list : Least Failure d → Least Gap d
  minimum-list (v′ , f) = extract v′ , λ q → f (construct q)

  minimum-tree : Least Gap d → Least Failure d
  minimum-tree (v′ , f) = construct v′ , λ q → f (extract q)

  -- Positive detection also has a constructive formulation. For
  -- infinitely many selectors the witnessing row can depend on ps.
  Detects : Set
  Detects = ∀ {t} → Seen full t → Σ I (λ i → Seen (rows i) t)

  Together : Set
  Together = ∀ ps → Σ I (λ i → Covers (rows i) ps)

  sufficient : Together → Detects
  sufficient cover q with cover (path q)
  ... | i , c = i , follow q c

  necessary : Detects → Together
  necessary find ps with find (enter ps (all ps))
  ... | i , q = i , read ps q

-- k binary selectors have exactly 2k positions. Number the two
-- positions of each selector consecutively, starting at zero.
twice : Nat → Nat
twice zero = zero
twice (suc k) = suc (suc (twice k))

shift : Position (Fin k) → Position (Fin (suc k))
shift (at s b) = at (fsuc s) b

number : Position (Fin k) → Fin (twice k)
number (at fzero left) = fzero
number (at fzero right) = fsuc fzero
number (at (fsuc s) b) = fsuc (fsuc (number (at s b)))

position : ∀ k → Fin (twice k) → Position (Fin k)
position zero ()
position (suc k) fzero = at fzero left
position (suc k) (fsuc fzero) = at fzero right
position (suc k) (fsuc (fsuc q)) = shift (position k q)

private
  shift-law : ∀ (p : Position (Fin k)) → number (shift p) ≡ fsuc (fsuc (number p))
  shift-law (at _ _) = refl

  num-pos : ∀ k i → number (position k i) ≡ i
  num-pos zero ()
  num-pos (suc k) fzero = refl
  num-pos (suc k) (fsuc fzero) = refl
  num-pos (suc k) (fsuc (fsuc i)) =
    trans (shift-law (position k i)) (cong fsuc (cong fsuc (num-pos k i)))

  pos-num : ∀ k p → position k (number p) ≡ p
  pos-num zero (at () _)
  pos-num (suc k) (at fzero left) = refl
  pos-num (suc k) (at fzero right) = refl
  pos-num (suc k) (at (fsuc s) b) = cong shift (pos-num k (at s b))

  table : ∀ n → (Fin n → A) → List A
  table zero f = []
  table (suc n) f = f fzero ∷ table n (λ i → f (fsuc i))

  length : ∀ n (f : Fin n → A) → size (table n f) ≡ n
  length zero f = refl
  length (suc n) f = cong suc (length n (λ i → f (fsuc i)))

  lookup : ∀ n (f : Fin n → Position S) {r} → Covers r (table n f) → ∀ i → r (f i)
  lookup zero f h ()
  lookup (suc n) f (a , _) fzero = a
  lookup (suc n) f (_ , h) (fsuc i) = lookup n (λ j → f (fsuc j)) h i

positions : ∀ k → List (Position (Fin k))
positions k = table (twice k) (position k)

complete : ∀ {r : Row (Fin k)} → Covers r (positions k) → ∀ p → r p
complete {k} {r} c p = transport (pos-num k p) (lookup (twice k) (position k) c (number p))
  where
  transport : ∀ {x y} → x ≡ y → r x → r y
  transport refl a = a

module Finite {k : Nat} {I : Set} (rows : I → Row (Fin k)) where
  private module P = Panel rows

  Total : I → Set
  Total i = ∀ p → rows i p

  needed : P.Detects → Σ I Total
  needed h with P.necessary h (positions k)
  ... | i , c = i , complete c

  enough : Σ I Total → P.Detects
  enough (i , h) = P.sufficient (λ ps → i , covers ps)
    where
    covers : ∀ ps → Covers (rows i) ps
    covers [] = tt
    covers (p ∷ ps) = h p , covers ps

  upper : (∀ i → ¬ Total i) → P.Failure (twice k)
  upper miss = P.construct (positions k , bound , λ i c → miss i (complete c))
    where
    bound : size (positions k) ≤ twice k
    bound rewrite length (twice k) (position k) = ≤-refl

  excludes : P.Failure d → ∀ i → ¬ Total i
  excludes (_ , _ , q , miss) i h with enough (i , h) q
  ... | j , seen = miss j seen

-- Sharpness. For each position i include the row retaining every
-- position except i. A missed list must contain every i, even if it
-- also contains repetitions. Its length is therefore at least 2k.
module Sharp (k : Nat) where
  M = Fin (twice k)
  Label = Position (Fin k)

  omit : M → Row (Fin k)
  omit i p = ¬ (number p ≡ i)

  private module P = Panel omit
  private module F = Finite omit

  private
    equal : ∀ {n} (i j : Fin n) → (i ≡ j) ⊎ ¬ (i ≡ j)
    equal fzero fzero = inl refl
    equal fzero (fsuc _) = inr (λ ())
    equal (fsuc _) fzero = inr (λ ())
    equal (fsuc i) (fsuc j) with equal i j
    ... | inl e = inl (cong fsuc e)
    ... | inr h = inr (λ e → h (fsuc-inj e))

    get : ∀ (ps : List Label) → Fin (size ps) → M
    get [] ()
    get (p ∷ ps) fzero = number p
    get (p ∷ ps) (fsuc i) = get ps i

    search : ∀ i ps → (Σ (Fin (size ps)) (λ j → get ps j ≡ i)) ⊎ Covers (omit i) ps
    search i [] = inr tt
    search i (p ∷ ps) with equal (number p) i
    ... | inl e = inl (fzero , e)
    ... | inr a with search i ps
    ...   | inl (j , e) = inl (fsuc j , e)
    ...   | inr c = inr (a , c)

    bound : ∀ ps → (∀ i → ¬ Covers (omit i) ps) → twice k ≤ size ps
    bound ps miss = fin-inj-le pick unique
      where
      found : ∀ i → Σ _ (λ j → get ps j ≡ i)
      found i with search i ps
      ... | inl x = x
      ... | inr c = ⊥-elim (miss i c)

      pick : M → Fin (size ps)
      pick i = Σ.fst (found i)

      unique : Injective pick
      unique {i} {j} e = trans (sym (Σ.snd (found i))) (trans (cong (get ps) e) (Σ.snd (found j)))

  upper : P.Failure (twice k)
  upper = F.upper (λ i h → h (position k i) (num-pos k i))

  lower : P.Failure d → twice k ≤ d
  lower h with P.extract h
  ... | ps , l , miss = ≤-trans (bound ps miss) l

  tight : P.Least P.Failure (twice k)
  tight = upper , lower

-- The finite-selector hypothesis of Finite.needed matters. Cutoff
-- i retains both inputs of selectors 0 through i-1. Every finite
-- tree is detected whenever it contains H, yet no row is total.
module Cutoffs where
  row : Nat → Row Nat
  row i (at j _) = j < i

  private module P = Panel row

  private
    raise : ∀ {m n ps} → m ≤ n → Covers (row m) ps → Covers (row n) ps
    raise {ps = []} h _ = tt
    raise {ps = at j _ ∷ ps} h (a , c) = ≤-trans a h , raise {ps = ps} h c

    impossible : ∀ i → ¬ (i < i)
    impossible zero ()
    impossible (suc i) (s≤s h) = impossible i h

  together : P.Together
  together [] = 0 , tt
  together (at j side ∷ ps) with together ps
  ... | i , c = max (suc j) i , upper-l (suc j) i , raise {ps = ps} (upper-r (suc j) i) c

  detects : P.Detects
  detects = P.sufficient together

  incomplete : ∀ i → ¬ (∀ p → row i p)
  incomplete i h = impossible i (h (at i left))
