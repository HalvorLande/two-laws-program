{-# OPTIONS --safe --without-K #-}

-- Cost of ADVANCE admission when a later adapter has the two indices
-- available but must be chosen before the selector. It has to retain
-- the original dependent evidence whenever the indices subsequently
-- agree. The result concerns a relation-preserving semantic model.
module Wall1.EvidenceDepth where

open import Agda.Primitive using (lzero)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Agda.Builtin.Unit using (⊤; tt)
open import Agda.Builtin.Bool using (true)
open import LawV2.SelfContainmentGenerativity using
  (Fin; fzero; fsuc; Injective; fin-inj-le; ¬_; ⊥; ⊥-elim;
   _×_; _,_; _⊎_; inl; inr; _≤_; _<_; z≤n; s≤s; ≤-refl; ≤-trans; cong; sym; trans)
open import Wall1.OpenNormalization using
  (Term; star; z; R; ask; nf; contract; _≈_; same; beta; join; under; sound)
open import Wall1.RelatedEvidence
open import Wall1.DirectedEvidence using (size; cycle; decide; cast)
open import Wall1.TiedEvidence using (u)
open import Wall1.SelectorLimit using (depth)
import Wall1.ReverseOrder as O

private
  variable
    x y a b : V
    i j k : Nat

-- Use equality of dependent pairs to avoid choosing a proof of
-- equality of indices in the definition of identity on ties.
Total : (V → Code lzero) → Set
Total P = Σ V (λ t → El (P t))

entry : ∀ (P : V → Code lzero) t → El (P t) → Total P
entry P t d = t , d

Identity : Adapter x y → Set₁
Identity {x} {y} F = ∀ S → eval S x ≡ eval S y →
  ∀ P d → entry P (eval S x) d ≡ entry P (eval S y) (F S P d)

Service : V → V → Set₁
Service x y = Σ (Adapter x y) λ F → Σ (Preserves {x} {y} F) λ _ → Identity {x} {y} F

self : ∀ x → Service x x
self x = (λ S P d → d) , (λ S T h P Q f b c p → p) , (λ S e P d → refl)

separate : Service x y → eval erased x ≡ eval erased y → nf x ≡ nf y
separate {x} {y} (F , par , keep) e = sound
  (forced x y F par (sym (cong snd (keep erased e (λ _ → bits) true))))

-- For unequal indices the adapter through the point suffices if
-- every coincidence occurs at the point itself.
private
  via : (P : V → Code lzero) (a b : V) → El (P a) → El (P b)
  via P a b d = fill P (backward P a d) b

  returns : (P : V → Code lzero) (a b : V) → a ≡ star → b ≡ star →
            ∀ d → entry P a d ≡ entry P b (via P a b d)
  returns P .star .star refl refl d = refl

through-point : ∀ x y → (∀ S → eval S x ≡ eval S y → eval S x ≡ star) → Service x y
through-point x y h = adapt x y , valid x y ,
  (λ S e P d → returns P _ _ (h S e) (trans (sym e) (h S e)) d)

-- Precisely the normal residual syntax of selector depth at most one:
-- all proper arguments of a selector contain no selector and hence
-- become the point. R is otherwise unrestricted.
data Flat : V → Set where
  empty : Flat star
  atom : Flat u
  node : Flat a → Flat b → ¬ (b ≡ star) → Flat (R a b)

private
  ordinary : ∀ (a b : V) → ¬ (b ≡ star) → contract a b ≡ R a b
  ordinary a star h = ⊥-elim (h refl)
  ordinary a z h = refl
  ordinary a (R b t) h = refl
  ordinary a (ask fzero b t) h = refl

  normal : Flat x → nf x ≡ x
  normal empty = refl
  normal atom = refl
  normal (node {a} {b} p q h) rewrite normal p | normal q = ordinary a b h

  collapsed : ∀ (S : Op) → S star star ≡ star → Flat x → eval S x ≡ star
  collapsed S h empty = refl
  collapsed S h atom = h
  collapsed S h (node p q g) rewrite collapsed S h p | collapsed S h q = refl

  one : ∀ (t : V) → (t ≡ star) ⊎ ¬ (t ≡ star)
  one star = inl refl
  one z = inr (λ ())
  one (R _ _) = inr (λ ())
  one (ask _ _ _) = inr (λ ())


module Visible (S : Op) (live : ¬ (S star star ≡ star)) where
  positive : Flat x → ¬ (x ≡ star) → ¬ (eval S x ≡ star)
  positive empty n h = n refl
  positive atom n h = live h
  positive (node {a} {b} p q n) _ h with
    trans (sym (ordinary (eval S a) (eval S b) (positive q n))) h
  ... | ()

  expand : Flat y → ¬ (y ≡ star) → ∀ x → eval S (R x y) ≡ R (eval S x) (eval S y)
  expand {y} q n x = ordinary _ _ (positive q n)

  bigger : Flat x → ¬ (x ≡ star) → size (S star star) ≤ size (eval S x)
  bigger empty n = ⊥-elim (n refl)
  bigger atom n = ≤-refl
  bigger (node {a} {b} p q n) _ rewrite expand q n a =
    ≤-trans (bigger q n) (≤-trans (O.pad (size (eval S a)) (size (eval S b))) O.inc)

  apart : Flat b → ¬ (b ≡ star) → ∀ a → ¬ (S star star ≡ eval S (R a b))
  apart {b} q n a e rewrite expand q n a =
    O.absurd (shift (cong size e) (s≤s (≤-trans (bigger q n)
         (O.pad (size (eval S a)) (size (eval S b))))))
    where
    shift : ∀ {i j} → i ≡ j → i < j → i < i
    shift refl h = h

  reflect : Flat x → Flat y → eval S x ≡ eval S y → x ≡ y
  reflect empty empty e = refl
  reflect empty atom e = ⊥-elim (live (sym e))
  reflect empty p@(node _ _ _) e = ⊥-elim (positive p (λ ()) (sym e))
  reflect atom empty e = ⊥-elim (live e)
  reflect atom atom e = refl
  reflect atom (node {a} _ q n) e = ⊥-elim (apart q n a e)
  reflect p@(node _ _ _) empty e = ⊥-elim (positive p (λ ()) e)
  reflect (node {a} _ q n) atom e = ⊥-elim (apart q n a (sym e))
  reflect (node {a} p q n) (node {c} r s m) e
    with trans (sym (expand q n a)) (trans e (expand s m c))
  ... | eq with reflect p r (left eq) | reflect q s (right eq)
    where
    left : ∀ {x y a b : V} → R x y ≡ R a b → x ≡ a
    left refl = refl
    right : ∀ {x y a b : V} → R x y ≡ R a b → y ≡ b
    right refl = refl
  ...   | refl | refl = refl

-- Every ordered pair may pass advance admission in this fragment.
-- The later operation is uniform in S and Q for that pair.
private
  equal-case : x ≡ y → Service x y
  equal-case {x} refl = self x

  different : Flat x → Flat y → ¬ (x ≡ y) → Service x y
  different {x} {y} fx fy no = through-point x y point
    where
    point : ∀ S → eval S x ≡ eval S y → eval S x ≡ star
    point S h with one (S star star)
    ... | inl gone = collapsed S gone fx
    ... | inr live = ⊥-elim (no (Visible.reflect S live fx fy h))

flat : Flat x → Flat y → Service x y
flat {x} {y} fx fy with decide x y | decide y x
... | inl h | inl g = equal-case (trans (sym (normal fx)) (trans (sound (cycle h g)) (normal fy)))
... | inr no | _ = different fx fy (λ { refl → no (cast same) })
... | _ | inr no = different fx fy (λ { refl → no (cast same) })

-- All sources of depth at most one land in that syntax after erasure.
import Wall1.ContextualReceipt as C
open import Wall1.OpenNormalization using (sub)
module Key = C.Verification

private
  open import Wall1.SelectorLimit using () renaming (depth-max to max)

  left : ∀ i j → i ≤ max i j
  left zero j = z≤n
  left (suc i) zero = ≤-refl
  left (suc i) (suc j) = s≤s (left i j)

  right : ∀ i j → j ≤ max i j
  right zero j = ≤-refl
  right (suc i) zero = z≤n
  right (suc i) (suc j) = s≤s (right i j)

  less-left : ∀ a b → depth a ≤ depth (R a b)
  less-left a b = left (depth a) (depth b)

  less-right : ∀ a b → depth b ≤ depth (R a b)
  less-right a b = right (depth a) (depth b)

  cleared : ∀ t → depth t ≤ 0 → Key.residual t ≡ star
  cleared star _ = refl
  cleared z _ = refl
  cleared (R a b) h rewrite cleared a (≤-trans (less-left a b) h)
                          | cleared b (≤-trans (less-right a b) h) = refl

  combine : Flat x → Flat y → Flat (contract x y)
  combine p empty = p
  combine p atom = node p atom (λ ())
  combine p (node a b n) = node p (node a b n) (λ ())

shallow : ∀ t → depth t ≤ 1 → Flat (Key.residual t)
shallow star _ = empty
shallow z _ = empty
shallow (R a b) h = combine (shallow a (≤-trans (less-left a b) h))
                            (shallow b (≤-trans (less-right a b) h))
shallow (ask fzero a b) (s≤s h) rewrite cleared a (≤-trans (less-left a b) h)
                                      | cleared b (≤-trans (less-right a b) h) = atom

-- A second selector layer changes the answer. Only the first
-- argument varies. No old mark occurs in these expressions.
tower : Nat → V
tower zero = u
tower (suc i) = R star (tower i)

source : Nat → V
source i = ask fzero (tower i) star

second-layer : ∀ i → depth (source i) ≡ 2
second-layer i = go (depth (tower i)) (law i)
  where
  go : ∀ j → j ≡ 1 → suc (max j 0) ≡ 2
  go .1 refl = refl
  law : ∀ i → depth (tower i) ≡ 1
  law zero = refl
  law (suc i) = law i

private
  tower-nf : ∀ i → nf (tower i) ≡ tower i
  tower-nf zero = refl
  tower-nf (suc i) rewrite tower-nf i = ordinary star (tower i) (not-star i)
    where
    not-star : ∀ i → ¬ (tower i ≡ star)
    not-star zero ()
    not-star (suc _) ()

  tower-raw : ∀ i → sub Key.forget (tower i) ≡ tower i
  tower-raw zero = refl
  tower-raw (suc i) rewrite tower-raw i = refl

  length : V → Nat
  length (ask _ a _) = length a
  length (R _ b) = suc (length b)
  length _ = 0

  measured : ∀ i → length (tower i) ≡ i
  measured zero = refl
  measured (suc i) = cong suc (measured i)

irreducible : ∀ i → Key.residual (source i) ≡ source i
irreducible i rewrite tower-raw i | tower-nf i = refl

rigid : ∀ i j → Service (source i) (source j) → i ≡ j
rigid i j w = trans (sym (measured i)) (trans (cong length eq) (measured j))
  where
  eq : source i ≡ source j
  eq = trans (sym (normal-source i))
    (trans (separate {source i} {source j} w refl) (normal-source j))
    where
    normal-source : ∀ k → nf (source k) ≡ source k
    normal-source k rewrite tower-nf k = refl

-- Offers may have arbitrary types and sizes. A later adapter can even
-- depend on both original indices. It may not be selected anew per S.
module Guard {D W : Set} (save : Nat → D) (offer : Nat → W)
             (Accept : D → W → Set) (honest : ∀ i → Accept (save i) (offer i))
             (serve : ∀ i j → Accept (save i) (offer j) → Service (source i) (source j)) where
  distinct : Injective save
  distinct {x = i} {j} eq = rigid i j (serve i j (transport eq (honest j)))
    where
    transport : ∀ {x y w} → x ≡ y → Accept y w → Accept x w
    transport refl h = h

  private
    number : Fin k → Nat
    number fzero = zero
    number (fsuc j) = suc (number j)

    number-inj : Injective (number {k})
    number-inj {x = fzero} {fzero} e = refl
    number-inj {x = fsuc i} {fsuc j} e = cong fsuc (number-inj (pred e))
      where
      pred : ∀ {i j} → suc i ≡ suc j → i ≡ j
      pred refl = refl

  no-finite : ∀ k (pack : D → Fin k) → ¬ (Injective pack)
  no-finite k pack h = O.absurd (fin-inj-le
    (λ (i : Fin (suc k)) → pack (save (number i))) (λ e → number-inj (distinct (h e))))
