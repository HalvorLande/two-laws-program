{-# OPTIONS --safe --without-K #-}

-- How much access to live selectors is required to return a GENERIC
-- expression? Each call may use every earlier result. All constructor
-- expressions, copies, and conversions in the fragment are free.
module Wall1.SelectorCost where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.List using (List; []; _∷_)
open import LawV2.SelfContainmentGenerativity using
  (Fin; fzero; fsuc; fin-inj-le; Injective; _≤_; ¬_; ⊥-elim; _⊎_; inl; inr; cong; sym; trans; subst)
open import Wall1.OpenNormalization using
  (Term; star; z; R; ask; _≈_; back; reduces; sound; nf; contract; idempotent)

private
  variable
    n : Nat
    i : Fin n
    a b p q t u : Term n
    xs ys zs : List (Term n)

size : ∀ {A : Set} → List A → Nat
size [] = zero
size (_ ∷ l) = suc (size l)

infix 4 _∈_ _⊆_ _occurs_
data _∈_ {A : Set} (v : A) : List A → Set where
  here : ∀ {l} → v ∈ (v ∷ l)
  there : ∀ {w l} → v ∈ l → v ∈ (w ∷ l)

_⊆_ : {A : Set} → List A → List A → Set
l ⊆ r = ∀ {v} → v ∈ l → v ∈ r

data Distinct {A : Set} : List A → Set where
  nil : Distinct []
  add : ∀ {v l} → ¬ (v ∈ l) → Distinct l → Distinct (v ∷ l)

-- Occurrences of selector-headed subterms, with both arguments.
data _occurs_ {n} : Term n → Term n → Set where
  head : ∀ {i p q} → ask i p q occurs ask i p q
  base : ∀ {u p q} → u occurs p → u occurs R p q
  arg : ∀ {u p q} → u occurs q → u occurs R p q
  left : ∀ {u i p q} → u occurs p → u occurs ask i p q
  right : ∀ {u i p q} → u occurs q → u occurs ask i p q

-- Arbitrary use of selectors is allowed *inside conversion proofs*.
-- They cannot insert a new live call into a normal form.
data Free {n} (l : List (Term n)) : Term n → Set where
  unit : Free l star
  mark : Free l z
  use : ∀ {p} → p ∈ l → Free l p
  elim : ∀ {p q} → Free l p → Free l q → Free l (R p q)
  convert : ∀ {p q} → Free l p → p ≈ q → Free l q

-- Newest result first. Receipt data can determine the whole schedule,
-- including the number and order of calls and every free expression.
data Schedule {n} : List (Term n) → Set where
  start : Schedule []
  pay : ∀ {i p q l} → Schedule l → Free l p → Free l q → Schedule (ask i p q ∷ l)

lift : xs ⊆ ys → Free xs p → Free ys p
lift h unit = unit
lift h mark = mark
lift h (use e) = use (h e)
lift h (elim p q) = elim (lift h p) (lift h q)
lift h (convert p e) = convert (lift h p) e

-- After normalization each surviving call must be a paid result.
values : List (Term n) → List (Term n)
values [] = []
values (p ∷ l) = nf p ∷ values l

same-size : (l : List (Term n)) → size (values l) ≡ size l
same-size [] = refl
same-size (_ ∷ l) = cong suc (same-size l)

Covers : List (Term n) → Term n → Set
Covers l v = ∀ {u} → u occurs v → u ∈ l

private
  Good : List (Term n) → Set
  Good l = ∀ {v} → v ∈ l → Covers (values l) (nf v)

  keep : Covers xs p → Covers xs q → Covers xs (R p q)
  keep h k (base w) = h w
  keep h k (arg w) = k w

  cut : (p q : Term n) → Covers xs p → Covers xs q → Covers xs (contract p q)
  cut p star h k = h
  cut p z h k = keep h k
  cut p (R _ _) h k = keep h k
  cut p (ask _ _ _) h k = keep h k

  covers : Good xs → Free xs p → Covers (values xs) (nf p)
  covers g unit ()
  covers g mark ()
  covers g (use e) = g e
  covers g (elim {p} {q} d e) = cut (nf p) (nf q) (covers g d) (covers g e)
  covers {xs = xs} g (convert d e) = subst (λ t → Covers (values xs) t) (sound e) (covers g d)

  good : Schedule xs → Good xs
  good start ()
  good (pay s d e) here head = here
  good (pay s d e) here (left w) = there (covers (good s) d w)
  good (pay s d e) here (right w) = there (covers (good s) e w)
  good (pay s d e) (there m) w = there (good s m w)

lower : Schedule xs → Free xs p → Covers (values xs) (nf p)
lower s = covers (good s)

-- Distinct witnesses for required subterms give a cardinal lower bound
-- without decidable equality on proof objects.
private
  at : ∀ {A : Set} (l : List A) → Fin (size l) → A
  at (v ∷ _) fzero = v
  at (_ ∷ l) (fsuc j) = at l j

  present : ∀ {A : Set} (l : List A) j → at l j ∈ l
  present (v ∷ _) fzero = here
  present (_ ∷ l) (fsuc j) = there (present l j)

  position : ∀ {A : Set} {v : A} {l} → v ∈ l → Fin (size l)
  position here = fzero
  position (there m) = fsuc (position m)

  retrieves : ∀ {A : Set} {v : A} {l} (m : v ∈ l) → at l (position m) ≡ v
  retrieves here = refl
  retrieves (there m) = retrieves m

  mono : ∀ {A : Set} (l : List A) → Distinct l → Injective (at l)
  mono [] d {()}
  mono (_ ∷ l) d {fzero} {fzero} e = refl
  mono (_ ∷ l) (add no d) {fzero} {fsuc j} e =
    ⊥-elim (no (subst (_∈ l) (sym e) (present l j)))
  mono (_ ∷ l) (add no d) {fsuc i} {fzero} e =
    ⊥-elim (no (subst (_∈ l) e (present l i)))
  mono (_ ∷ l) (add no d) {fsuc i} {fsuc j} e = cong fsuc (mono l d e)

count : ∀ {A : Set} {l r : List A} → Distinct l → l ⊆ r → size l ≤ size r
count {l = l} {r} d h = fin-inj-le (λ j → position (h (present l j)))
  (λ {i} {j} e → mono l d (trans (sym (retrieves (h (present l i))))
    (trans (cong (at r) e) (retrieves (h (present l j))))))

-- Construct an optimal straight-line program from the normal form.
-- A left-to-right traversal remembers a result on its first use.
private
  Dec : Set → Set
  Dec P = P ⊎ ¬ P

  eq-fin : (j k : Fin n) → Dec (j ≡ k)
  eq-fin fzero fzero = inl refl
  eq-fin fzero (fsuc k) = inr (λ ())
  eq-fin (fsuc j) fzero = inr (λ ())
  eq-fin (fsuc j) (fsuc k) with eq-fin j k
  ... | inl refl = inl refl
  ... | inr no = inr (λ { refl → no refl })

  equal : (p q : Term n) → Dec (p ≡ q)
  equal star star = inl refl
  equal star z = inr (λ ())
  equal star (R _ _) = inr (λ ())
  equal star (ask _ _ _) = inr (λ ())
  equal z star = inr (λ ())
  equal z z = inl refl
  equal z (R _ _) = inr (λ ())
  equal z (ask _ _ _) = inr (λ ())
  equal (R _ _) star = inr (λ ())
  equal (R _ _) z = inr (λ ())
  equal (R _ _) (ask _ _ _) = inr (λ ())
  equal (R p q) (R a b) with equal p a | equal q b
  ... | inl refl | inl refl = inl refl
  ... | inr no | _ = inr (λ { refl → no refl })
  ... | _ | inr no = inr (λ { refl → no refl })
  equal (ask _ _ _) star = inr (λ ())
  equal (ask _ _ _) z = inr (λ ())
  equal (ask _ _ _) (R _ _) = inr (λ ())
  equal (ask i p q) (ask j a b) with eq-fin i j | equal p a | equal q b
  ... | inl refl | inl refl | inl refl = inl refl
  ... | inr no | _ | _ = inr (λ { refl → no refl })
  ... | _ | inr no | _ = inr (λ { refl → no refl })
  ... | _ | _ | inr no = inr (λ { refl → no refl })

  find : (p : Term n) (l : List (Term n)) → Dec (p ∈ l)
  find p [] = inr (λ ())
  find p (q ∷ l) with equal p q | find p l
  ... | inl refl | _ = inl here
  ... | inr h | inl m = inl (there m)
  ... | inr h | inr k = inr (λ { here → h refl ; (there m) → k m })

  record Built {n} (t : Term n) (l : List (Term n)) : Set where
    constructor build
    field
      log : List (Term n)
      retains : l ⊆ log
      result : Free log t
      ordered : Schedule l → Schedule log
      unique : Distinct l → Distinct log
      paid : ∀ {v} → v ∈ log → (v ∈ l) ⊎ (v occurs t)
  open Built

  trace : ∀ {l : List (Term n)} {p q t : Term n} (x : Built p l) (y : Built q (log x)) →
          (∀ {v} → v occurs p → v occurs t) → (∀ {v} → v occurs q → v occurs t) →
          ∀ {v} → v ∈ log y → (v ∈ l) ⊎ (v occurs t)
  trace x y f g m with paid y m
  ... | inr h = inr (g h)
  ... | inl j with paid x j
  ...   | inl k = inl k
  ...   | inr h = inr (f h)

  merge : ∀ {l : List (Term n)} {p q : Term n} (x : Built p l) → Built q (log x) → Built (R p q) l
  merge x y = build (log y) (λ m → retains y (retains x m))
    (elim (lift (retains y) (result x)) (result y))
    (λ s → ordered y (ordered x s)) (λ d → unique y (unique x d))
    (trace x y base arg)

  share : ∀ {l : List (Term n)} {p q : Term n} (i : Fin n) (x : Built p l) →
          Built q (log x) → Built (ask i p q) l
  share {p = p} {q} i x y with find (ask i p q) (log y)
  ... | inl m = build (log y) (λ e → retains y (retains x e)) (use m)
    (λ s → ordered y (ordered x s)) (λ d → unique y (unique x d))
    (trace x y left right)
  ... | inr no = build (ask i p q ∷ log y) (λ e → there (retains y (retains x e))) (use here)
    (λ s → pay (ordered y (ordered x s)) (lift (retains y) (result x)) (result y))
    (λ d → add no (unique y (unique x d)))
    (λ { here → inr head ; (there m) → trace x y left right m })

  collect : (t : Term n) (l : List (Term n)) → Built t l
  collect star l = build l (λ e → e) unit (λ s → s) (λ d → d) inl
  collect z l = build l (λ e → e) mark (λ s → s) (λ d → d) inl
  collect (R p q) l = merge (collect p l) (collect q (log (collect p l)))
  collect (ask i p q) l = share i (collect p l) (collect q (log (collect p l)))

calls : Term n → List (Term n)
calls p = log (collect (nf p) [])

cost : Term n → Nat
cost p = size (calls p)

order : (p : Term n) → Schedule (calls p)
order p = ordered (collect (nf p) []) start

attains : (p : Term n) → Free (calls p) p
attains p = convert (result (collect (nf p) [])) (back (reduces p))

distinct : (p : Term n) → Distinct (calls p)
distinct p = unique (collect (nf p) []) nil

relevant : ∀ (p : Term n) {v} → v ∈ calls p → v occurs nf p
relevant p m with paid (collect (nf p) []) m
... | inl ()
... | inr h = h

minimum : (p : Term n) → Schedule xs → Free xs p → cost p ≤ size xs
minimum {xs = xs} p s h = subst (cost p ≤_) (same-size xs)
  (count (distinct p) (λ m → lower s h (relevant p m)))

-- Conversely, every surviving selector subterm occurs in the list,
-- with no change of representative.
private
  NormalBelow : Term n → Set
  NormalBelow t = ∀ {v} → v occurs t → nf v ≡ v

  children : NormalBelow p → NormalBelow q → NormalBelow (R p q)
  children h k (base e) = h e
  children h k (arg e) = k e

  keep-normal : (p q : Term n) → NormalBelow p → NormalBelow q → NormalBelow (contract p q)
  keep-normal p star h k = h
  keep-normal p z h k = children h k
  keep-normal p (R _ _) h k = children h k
  keep-normal p (ask _ _ _) h k = children h k

  below : (p : Term n) → NormalBelow (nf p)
  below star ()
  below z ()
  below (R p q) = keep-normal (nf p) (nf q) (below p) (below q)
  below (ask i p q) head = idempotent (ask i p q)
  below (ask i p q) (left e) = below p e
  below (ask i p q) (right e) = below q e

  stable-list : (l : List (Term n)) → (∀ {u} → u ∈ l → nf u ≡ u) → values l ≡ l
  stable-list [] h = refl
  stable-list (t ∷ l) h = trans (cong (_∷ values l) (h here))
    (cong (t ∷_) (stable-list l (λ e → h (there e))))

all-calls : (p : Term n) → Covers (calls p) (nf p)
all-calls p e = subst (_ ∈_) (stable-list (calls p) (λ h → below p (relevant p h)))
                      (lower (order p) (attains p) e)

invariant : p ≈ q → cost p ≡ cost q
invariant e = cong (λ t → size (log (collect t []))) (sound e)
