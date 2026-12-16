{-# OPTIONS --safe --without-K #-}

module Wall1.TransportTree where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import LawV2.GenericSubstitutionNaturality
open import LawV2.SelfContainmentGenerativity using (_≤_; z≤n; s≤s; ≤-refl; ≤-trans)
open import Wall1.ForkTree using (Tree; _[_]; hole; point; fork; eval; op; pat; Builds; node; copy; const; subst-eval)
open import Wall1.SpecializeDiamond using (by-eq; same)
open import Wall1.TransportCost as T hiding (node)
import Wall1.ConsumerSyntax as K
import Wall1.CompositionSyntax as C

private variable
  V : Set
  a b t : Tree
  i j n : Nat

max : Nat → Nat → Nat
max zero n = n
max (suc n) zero = suc n
max (suc i) (suc j) = suc (max i j)

height : Tree → Nat
height point = 0
height hole = 0
height (fork a b) = suc (max (height a) (height b))

left : ∀ i j → i ≤ max i j
left zero j = z≤n
left (suc i) zero = ≤-refl
left (suc i) (suc j) = s≤s (left i j)

right : ∀ i j → j ≤ max i j
right zero j = ≤-refl
right (suc i) zero = z≤n
right (suc i) (suc j) = s≤s (right i j)

join : i ≤ n → j ≤ n → max i j ≤ n
join z≤n q = q
join (s≤s p) z≤n = s≤s p
join (s≤s p) (s≤s q) = s≤s (join p q)

record Fits (n : Nat) (t : Tree) : Set where
  constructor fits
  field
    ground : Builds point t
    budget : height t ≤ n
open Fits public

tree : (t : Tree) {x : KTm V} → Tip x → Shape (eval t x)
tree point h = tip point′
tree hole h = tip h
tree (fork a b) h = T.node constant (tree a h) (tree b h)

read : ∀ {u : V} → (t : Tree) → Bound n (eval t (k-var u)) k-unit → Fits n t
read point (leaf _) = fits const z≤n
read hole ()
read (fork a b) (branch h k) with read a h | read b k
... | fits x i | fits y j = fits (node x y) (s≤s (join i j))

-- Remove *all* bottom forks simultaneously with the single receipt
-- R(*,*) → *. A body may use its one argument more than once.
record Layer (t : Tree) (n : Nat) : Set₁ where
  constructor layer
  field
    next : Tree
    fits′ : Fits n next
    body : ∀ {V} → KTm (Lift V)
    before : ∀ {V} (x : KTm V) → C.cut (op k-unit k-unit) body ≡ eval t x
    after : ∀ {V} (x : KTm V) → C.cut k-unit body ≡ eval next x
open Layer

shave : (t : Tree) → Fits (suc n) t → Layer t n
shave point h = layer point (fits const z≤n) k-unit (λ x → refl) (λ x → refl)
shave hole (fits () _)
shave (fork point point) h = layer point (fits const z≤n) (k-var bound) (λ x → refl) (λ x → refl)
shave (fork hole b) (fits (node () _) _)
shave (fork a hole) (fits (node _ ()) _)
shave {n = zero} (fork (fork a b) c) (fits h (s≤s e)) = absurd (≤-trans (left _ (height c)) e)
  where absurd : ∀ {i} → suc i ≤ zero → Layer (fork (fork a b) c) 0
        absurd ()
shave {n = zero} (fork point (fork b c)) (fits h (s≤s ()))
shave {n = suc n} (fork a b) (fits (node x y) (s≤s h))
  with shave a (fits x (≤-trans (left _ (height b)) h)) | shave b (fits y (≤-trans (right (height a) _) h))
... | l | r = layer (fork (next l) (next r))
  (fits (node (ground (fits′ l)) (ground (fits′ r)))
        (s≤s (join (budget (fits′ l)) (budget (fits′ r)))))
  (op (body l) (body r))
  (λ i → cong₂ op (before l i) (before r i))
  (λ i → cong₂ op (after l i) (after r i))

-- Exact budget (unused rounds may be padded by a constant predicate).
collapse : (n : Nat) (t : Tree) → Fits n t → (x : KTm V) → Trace n (eval t x) k-unit
collapse zero point h x = finish same
collapse zero hole (fits () _) x
collapse zero (fork a b) (fits h ()) x
collapse (suc n) t h x with shave t h
... | l = issue (k-lam k-unit-ty k-unit-ty) k-unit (body l)
  (by-eq (sym (before l x))) (start (by-eq (after l x)) (collapse n (next l) (fits′ l) x))

minimum : ∀ {u : V} (t : Tree) → Trace n (eval t (k-var u)) k-unit → Fits n t
minimum t h = read t (lower (tree t variable′) point′ h)

close : (t : Tree) → Fits (height t) (t [ point ])
close point = fits const z≤n
close hole = fits const z≤n
close (fork a b) with close a | close b
... | fits h i | fits k j = fits (node h k)
  (s≤s (join (≤-trans i (left _ (height b))) (≤-trans j (right (height a) _))))
