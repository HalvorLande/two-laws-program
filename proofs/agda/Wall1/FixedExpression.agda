{-# OPTIONS --safe --without-K #-}

-- No externally chosen budget. The receiver is ONE term of the same
-- grammar. Its first selector is supplied late and opaque. Each other
-- selector is a binary contextual argument supplied earlier. The early
-- bodies may be arbitrarily large, duplicate their arguments, use the
-- open mark, or ignore either argument. They cannot name the late one.
module Wall1.FixedExpression where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import LawV2.SelfContainmentGenerativity using
  (Fin; fzero; fsuc; _×_; _,_; _≤_; z≤n; s≤s; ¬_; cong; trans; sym; subst)
open import Wall1.OpenNormalization hiding (necessary)
import Wall1.FixedNeutral as F
import Wall1.SelectorCost as C
import Wall1.SelectorLimit as L

private
  variable
    n : Nat

Data : Nat → Set
Data n = Fin n → Body zero

-- Plug early bodies into the receiver, leaving the live call first.
up : Body zero → Body 1
up first = first
up second = second
up point = point
up neutral = neutral
up (rec b t) = rec (up b) (up t)

open-slots : Data n → Sub (suc n) 1
open-slots d = images z (λ { fzero → call fzero first second ; (fsuc i) → up (d i) })

-- Direct execution at one of the given terminal operations.
run : Term (suc n) → Data n → Body zero → Term zero
run e d b = sub (images z (λ { fzero → b ; (fsuc i) → d i })) e

private
  fill-body : ∀ b c u v → sub (images {1} z b) (apply (up c) u v) ≡
                apply c (sub (images {1} z b) u)
                        (sub (images {1} z b) v)
  fill-body b first u v = refl
  fill-body b second u v = refl
  fill-body b point u v = refl
  fill-body b neutral u v = refl
  fill-body b (rec a t) u v rewrite fill-body b a u v | fill-body b t u v = refl

-- Reindexing is derived, not an input field on a claimed service.
commutes : ∀ (e : Term (suc n)) d b →
           sub (images {1} z b) (sub (open-slots d) e) ≡ run e d (b fzero)
commutes star d b = refl
commutes z d b = refl
commutes (R p q) d b rewrite commutes p d b | commutes q d b = refl
commutes (ask fzero p q) d b rewrite commutes p d b | commutes q d b = refl
commutes (ask (fsuc i) p q) d b
  rewrite fill-body b (d i) (sub (open-slots d) p) (sub (open-slots d) q)
        | commutes p d b | commutes q d b = refl

-- A post-substitution selector in normal form must come from a live
-- subterm already present in the original expression. Copying a result
-- can introduce repeated occurrences but cannot introduce new values.
private
  data Live {n} : Term (suc n) → Set where
    late : ∀ {p q} → Live (ask fzero p q)

  Origin : Data n → Term (suc n) → Term 1 → Set
  Origin {n} d e u = Σ (Term (suc n)) λ v →
    (v C.occurs e) × Live v × (nf (sub (open-slots d) v) ≡ u)

  Safe : Data n → Term (suc n) → Term 1 → Set
  Safe d e t = ∀ {u} → u C.occurs nf t → Origin d e u

  move : ∀ {d : Data n} {p e t} → (∀ {v} → v C.occurs p → v C.occurs e) →
         Safe d p t → Safe d e t
  move k h w with h w
  ... | v , occ , rest = v , k occ , rest

  combine : ∀ {d : Data n} {e} (a b : Term 1) → Safe d e a → Safe d e b → Safe d e (R a b)
  combine {d = d} {e} a b h k with nf b
  ... | star = h
  ... | z = λ { (C.base w) → h w ; (C.arg w) → k w }
  ... | R _ _ = λ { (C.base w) → h w ; (C.arg w) → k w }
  ... | ask _ _ _ = λ { (C.base w) → h w ; (C.arg w) → k w }

  prior : ∀ {d : Data n} {e} b (u v : Term 1) → Safe d e u → Safe d e v →
          Safe d e (apply (up b) u v)
  prior first u v h k = h
  prior second u v h k = k
  prior point u v h k ()
  prior neutral u v h k ()
  prior (rec a b) u v h k = combine (apply (up a) u v) (apply (up b) u v)
    (prior a u v h k) (prior b u v h k)

  origin : (d : Data n) (e : Term (suc n)) → Safe d e (sub (open-slots d) e)
  origin d star ()
  origin d z ()
  origin d (R p q) = combine (sub (open-slots d) p) (sub (open-slots d) q)
    (move {t = sub (open-slots d) p} C.base (origin d p)) (move {t = sub (open-slots d) q} C.arg (origin d q))
  origin d (ask fzero p q) C.head = ask fzero p q , C.head , late , refl
  origin d (ask fzero p q) (C.left w) with origin d p w
  ... | v , occ , rest = v , C.left occ , rest
  origin d (ask fzero p q) (C.right w) with origin d q w
  ... | v , occ , rest = v , C.right occ , rest
  origin d (ask (fsuc i) p q) =
    prior (d i) (sub (open-slots d) p) (sub (open-slots d) q)
      (move {t = sub (open-slots d) p} C.left (origin d p)) (move {t = sub (open-slots d) q} C.right (origin d q))

  -- Filter the *distinct* normal calls of the fixed expression.
  select : List (Term (suc n)) → List (Term (suc n))
  select [] = []
  select (star ∷ xs) = select xs
  select (z ∷ xs) = select xs
  select (R _ _ ∷ xs) = select xs
  select (ask (fsuc _) _ _ ∷ xs) = select xs
  select (ask fzero p q ∷ xs) = ask fzero p q ∷ select xs

  selected : ∀ {v : Term (suc n)} {l} → Live v → v C.∈ l → v C.∈ select l
  selected late C.here = C.here
  selected {l = star ∷ l} h (C.there e) = selected h e
  selected {l = z ∷ l} h (C.there e) = selected h e
  selected {l = R _ _ ∷ l} h (C.there e) = selected h e
  selected {l = ask (fsuc _) _ _ ∷ l} h (C.there e) = selected h e
  selected {l = ask fzero _ _ ∷ l} h (C.there e) = C.there (selected h e)

  outputs : Data n → List (Term (suc n)) → List (Term 1)
  outputs d [] = []
  outputs d (v ∷ vs) = nf (sub (open-slots d) v) ∷ outputs d vs

  found : ∀ (d : Data n) {l v} → v C.∈ l → nf (sub (open-slots d) v) C.∈ outputs d l
  found d C.here = C.here
  found d (C.there h) = C.there (found d h)

  length : ∀ (d : Data n) vs → C.size (outputs d vs) ≡ C.size vs
  length d [] = refl
  length d (_ ∷ vs) = cong suc (length d vs)

capacity : Term (suc n) → Nat
capacity e = C.size (select (C.calls e))

-- No bound on the number or size of early data values is assumed.
bound : ∀ (e : Term (suc n)) d → C.cost (sub (open-slots d) e) ≤ capacity e
bound e d = subst (C.cost result ≤_) (length d nodes) (C.count (C.distinct result) subset)
  where
  result = sub (open-slots d) e
  nodes = select (C.calls e)
  subset : C.calls result C.⊆ outputs d nodes
  subset {v} m with origin d (nf e)
    (subst (v C.occurs_) (stable (open-slots d) e) (C.relevant result m))
  ... | x , occurs , live , eq =
    subst (λ u → u C.∈ outputs d nodes) eq (found d (selected live (C.all-calls e occurs)))

Passes : Term (suc n) → Data n → Term 1 → Set
Passes e d p =
  (run e d (body (F.plain {1}) fzero) ≈ sub F.plain p) ×
  (run e d (body (F.tagged {1}) fzero) ≈ sub F.tagged p)

reflects : ∀ (e : Term (suc n)) d p → Passes e d p → sub (open-slots d) e ≈ p
reflects e d p (h , k) = F.separates (sub (open-slots d) e) p
  (join (identical (commutes e d (body (F.plain {1})))) h)
  (join (identical (commutes e d (body (F.tagged {1})))) k)

necessary : ∀ (e : Term (suc n)) d p → Passes e d p → C.cost p ≤ capacity e
necessary e d p h = subst (_≤ capacity e) (C.invariant (reflects e d p h)) (bound e d)

private
  impossible : ∀ k → ¬ (suc k ≤ k)
  impossible zero ()
  impossible (suc k) (s≤s h) = impossible k h

-- For each proposed receiver a single depth-one term defeats ALL
-- fillings of all its early contextual arguments. Even a different
-- choice of filling per source term cannot make this receiver adequate.
challenge : Term (suc n) → Term 1
challenge e = L.flat (suc (capacity e))

shallow : (e : Term (suc n)) → L.depth (challenge e) ≡ 1
shallow e = L.depth-one (capacity e)

fails : (e : Term (suc n)) (d : Data n) → ¬ Passes e d (challenge e)
fails e d h = impossible (capacity e) (subst (_≤ capacity e)
  (L.flat-cost (suc (capacity e))) (necessary e d (challenge e) h))
