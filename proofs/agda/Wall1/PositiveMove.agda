{-# OPTIONS --safe --without-K #-}

-- One positive requirement on a returned Unit term r. For history v
-- it must be possible to move from L(v) to r. The proof may depend on
-- v even when the same r is returned for every member of a finite set.
module Wall1.PositiveMove where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import LawV2.SelfContainmentGenerativity using
  (Fin; fzero; fsuc; _≤_; _<_; z≤n; s≤s; ≤-refl; ≤-trans; ¬_;
   fin-inj-le; iso-to-inj; inl; inr; cong; sym)
open import LawV2.WeakeningMarginalProvenance using
  (+-assoc; +-comm; +-suc-right; ≤-add-right; fin-sum-to; fin-sum-iso)
open import Wall1.OpenNormalization
open import Wall1.TerminalRecovery using (U)
open import Wall1.DirectedEvidence using
  (_↝_; forward; cast; then-do; map-R; _⊑_; skip; keep; mark; prune; size)
open import Wall1.ObservedProgram public using (tower)
import Wall1.ReverseOrder as O
import Wall1.SmallEvidence as E

private
  variable
    n i j k : Nat
    a b t : U

L : U → U
L t = R star t

private
  grow : ∀ (a b : U) → a ↝ R a b
  grow a b = then-do (cast (back (beta a))) (map-R (cast same) (forward b))

finite : (v : Fin n → U) → Σ U λ r → ∀ i → L (v i) ↝ r
finite {zero} v = star , λ ()
finite {suc n} v with finite {n} (λ i → v (fsuc i))
... | r , ok = R r (v fzero) , serve
  where
  serve : ∀ i → L (v i) ↝ R r (v fzero)
  serve fzero = map-R (forward r) (cast same)
  serve (fsuc i) = then-do (ok i) (grow r (v fzero))

finite-raw : (v : Fin n → U) → Σ U λ r → ∀ i → E.Delivers (L (v i)) r
finite-raw v with finite v
... | r , ok = r , λ i → E.build (ok i)

-- Count right turns exactly. Replacing a subtree by the point can
-- remove a leaf. It cannot change this count for any surviving leaf.
data At : U → Nat → Set where
  leaf : At z zero
  base : At a i → At (R a b) i
  arg : At b i → At (R a b) (suc i)

private
  lift : a ⊑ b → At a i → At b i
  lift mark leaf = leaf
  lift (skip h) p = base (lift h p)
  lift (keep h k) (base p) = base (lift h p)
  lift (keep h k) (arg p) = arg (lift k p)

  expand : ∀ (a b : U) → At (contract a b) i → At (R a b) i
  expand a star p = base p
  expand a z p = p
  expand a (R _ _) p = p

  before : ∀ t → At (nf t) i → At t i
  before z leaf = leaf
  before (R a b) p with expand (nf a) (nf b) p
  ... | base h = base (before a h)
  ... | arg h = arg (before b h)

  normal : ∀ i → nf (tower i) ≡ tower i
  normal zero = refl
  normal (suc zero) = refl
  normal (suc (suc i)) rewrite normal (suc i) = refl

  spine : ∀ i → At (tower i) i
  spine zero = leaf
  spine (suc i) = arg (spine i)

find : ∀ i t → tower i ↝ t → At t i
find i t h with prune h
... | k rewrite normal i = before t (lift k (spine i))

make : At t i → tower i ↝ t
make leaf = cast same
make (base h) = then-do (make h) (grow _ _)
make (arg h) = map-R (forward _) (make h)

-- A path of depth i accounts for i recursors, in addition to every
-- occurrence of z in the term. Points cost zero in DirectedEvidence.
leaves : U → Nat
leaves star = zero
leaves z = 1
leaves (R a b) = leaves a + leaves b

private
  sum : ∀ {a b c d} → a ≤ b → c ≤ d → a + c ≤ b + d
  sum {b = b} z≤n h = ≤-trans h (O.pad b _)
  sum (s≤s e) h = s≤s (sum e h)

  cheap : (t : U) → leaves t ≤ size t
  cheap star = z≤n
  cheap z = ≤-refl
  cheap (R a b) = ≤-trans (sum (cheap a) (cheap b)) O.inc

room : At t i → i + leaves t ≤ size t
room leaf = ≤-refl
room (base {a = a} {i = i} {b = b} h) rewrite sym (+-assoc i (leaves a) (leaves b)) =
  ≤-trans (sum (room h) (cheap b)) O.inc
room (arg {b = b} {i = i} {a = a} h)
  rewrite sym (+-assoc i (leaves a) (leaves b)) | +-comm i (leaves a)
        | +-assoc (leaves a) i (leaves b) = s≤s (sum (cheap a) (room h))

-- Choose a tower exceeding the depth available to every member of
-- the finite menu, independently of any policy for selecting a reply.
private
  total : (Fin n → U) → Nat
  total {zero} out = zero
  total {suc n} out = size (out fzero) + total (λ i → out (fsuc i))

  each : (out : Fin n → U) → ∀ i → size (out i) ≤ total out
  each out fzero = ≤-add-right _ _
  each {suc n} out (fsuc i) = ≤-trans (each {n} (λ j → out (fsuc j)) i) (O.pad _ _)

unbounded : (out : Fin k → U) → Σ U λ t → ∀ i → ¬ (L t ↝ out i)
unbounded out = tower (total out) , λ i h →
  O.absurd (≤-trans (≤-add-right _ (leaves (out i)))
    (≤-trans (room (find (suc (total out)) (out i) h)) (each out i)))

unbounded-raw : (out : Fin k → U) → Σ U λ t → ∀ i → ¬ E.Delivers (L t) (out i)
unbounded-raw out with unbounded out
... | t , no = t , λ i h → no i (E.read {L t} {out i} h)

-- Different right depths require different variable occurrences.
private
  code : At t i → Fin (leaves t)
  code leaf = fzero
  code (base {a = a} {b = b} h) = fin-sum-to {leaves a} {leaves b} (inl (code h))
  code (arg {b = b} {a = a} h) = fin-sum-to {leaves a} {leaves b} (inr (code h))

  read-code : ∀ {t i j} (p : At t i) (q : At t j) → code p ≡ code q → i ≡ j
  read-code leaf leaf _ = refl
  read-code (base {a = a} {b = b} p) (base q) e = read-code p q
    (left (iso-to-inj (fin-sum-iso (leaves a) (leaves b)) {inl (code p)} {inl (code q)} e))
    where
    left : ∀ {i j : Fin (leaves a)} → inl {B = Fin (leaves b)} i ≡ inl j → i ≡ j
    left refl = refl
  read-code (base {a = a} {b = b} p) (arg q) e
    with iso-to-inj (fin-sum-iso (leaves a) (leaves b)) {inl (code p)} {inr (code q)} e
  ... | ()
  read-code (arg {b = b} {a = a} p) (base q) e
    with iso-to-inj (fin-sum-iso (leaves a) (leaves b)) {inr (code p)} {inl (code q)} e
  ... | ()
  read-code (arg {b = b} {a = a} p) (arg q) e = cong suc (read-code p q
    (right (iso-to-inj (fin-sum-iso (leaves a) (leaves b)) {inr (code p)} {inr (code q)} e)))
    where
    right : ∀ {i j : Fin (leaves b)} → inr {A = Fin (leaves a)} i ≡ inr j → i ≡ j
    right refl = refl

  rank : Fin n → Nat
  rank fzero = zero
  rank (fsuc i) = suc (rank i)

  below : (i : Fin n) → rank i < n
  below fzero = s≤s z≤n
  below (fsuc i) = s≤s (below i)

  pred : suc i ≡ suc j → i ≡ j
  pred refl = refl

  unique : (i j : Fin n) → rank i ≡ rank j → i ≡ j
  unique fzero fzero _ = refl
  unique (fsuc i) (fsuc j) e = cong fsuc (unique i j (pred e))

Covers : Nat → U → Set
Covers n r = ∀ i → i < n → L (tower i) ↝ r

variables : ∀ n r → Covers n r → n ≤ leaves r
variables n r serve = fin-inj-le (λ i → code (locate i))
  (λ {i} {j} e → unique i j (pred (read-code (locate i) (locate j) e)))
  where
  locate : ∀ (i : Fin n) → At r (suc (rank i))
  locate i = find (suc (rank i)) r (serve (rank i) (below i))

-- The largest request forces n recursors. The n distinct requests
-- also force n leaves. These two costs add.
lower : ∀ n r → Covers n r → n + n ≤ size r
lower zero _ _ = z≤n
lower (suc n) r serve = ≤-trans (sum ≤-refl (variables (suc n) r serve))
  (room (find (suc n) r (serve n ≤-refl)))

private
  -- n+1 copies of z, at right depths 0 through n.
  comb : Nat → U
  comb zero = z
  comb (suc n) = R z (comb n)

  occurs : ∀ n i → i < suc n → At (comb n) i
  occurs zero zero _ = leaf
  occurs zero (suc i) (s≤s ())
  occurs (suc n) zero _ = base leaf
  occurs (suc n) (suc i) (s≤s e) = arg (occurs n i e)

  cost : ∀ n → size (comb n) ≡ suc (n + n)
  cost zero = refl
  cost (suc n) rewrite cost n | +-suc-right n n = refl

compact : Nat → U
compact zero = star
compact (suc n) = L (comb n)

upper : ∀ n → Covers n (compact n)
upper zero i ()
upper (suc n) i e = make (arg (occurs n i e))

exact : ∀ n → size (compact n) ≡ n + n
exact zero = refl
exact (suc n) rewrite cost n | +-suc-right n n = refl

lower-raw : ∀ n r → (∀ i → i < n → E.Delivers (L (tower i)) r) → n + n ≤ size r
lower-raw n r h = lower n r (λ i e → E.read {L (tower i)} {r} (h i e))

upper-raw : ∀ n i → i < n → E.Delivers (L (tower i)) (compact n)
upper-raw n i e = E.build (upper n i e)
