{-# OPTIONS --safe --without-K #-}

module Wall1.BehaveRelation where

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.GenericSubstitutionNaturality
import Wall1.ConsumerSyntax as K
open import Wall1.ProjectStep
import Wall1.ProjectOld as O
open O using (Old)
import Wall1.ProjectPaths as P
import Wall1.RepresentStrip as L
import Wall1.ProjectSub as U
open import Wall1.CompositionSyntax using (here; up; cut; one; under; drop)
import Wall1.TransportJoin as J
open J using (_≈_)
import Wall1.TransportCongruence as G
open import Wall1.ReflectBackend using (_×_)
open import Wall1.BehavePoint using (Stable; Must; delay; constant)

private variable
  V W Z : Set
  a b c d f g i j r s t u v w x y z A B : KTm V

import Wall1.BehavePoint as D
import Wall1.BehaveFrame as H
open import Wall1.BehaveFrame using (Wait)

-- A partial equivalence relation on the actual mixed expressions.
-- Its domain consists of terms related to themselves. No requirement
-- that function values can be compared by inspecting their syntax.
record Rel (V : Set) : Set₁ where
  field
    eq : KTm V → KTm V → Set
    flip : ∀ {x y} → eq x y → eq y x
    chain : ∀ {x y z} → eq x y → eq y z → eq x z
    reduct : ∀ {x y z} → Steps x y → eq x z → eq y z
    old : ∀ {x y z} → x ≈ y → eq y z → eq x z
    wait : ∀ {x y z} → Wait x y → eq y z → eq x z
open Rel public

private variable
  X Y Z′ : Rel V

self : (X : Rel V) → eq X t u → eq X t t
self X h = chain X h (flip X h)

both : (X : Rel V) → t ≈ a → u ≈ b → eq X a b → eq X t u
both X e g h = old X e (flip X (old X g (flip X h)))

observe : (X : Rel V) → eq X t u → Steps t a → Steps u b → eq X a b
observe X h p q = reduct X p (flip X (reduct X q (flip X h)))

Unit : Rel V
eq Unit t u = Stable t × Stable u
flip Unit (h , k) = k , h
chain Unit (h , _) (_ , k) = h , k
reduct Unit p (h , k) = D.later h p , k
old Unit e (h , k) = D.change e h , k
wait Unit p (h , k) = H.must p h , k

unique : ∀ {i j : V} {t : KTm V} → Must t (k-var i) → Must t (k-var j) → i ≡ j
unique h k with k (h done)
... | done = refl

Payload : Rel V
eq Payload t u = Σ _ λ i → Must t (k-var i) × Must u (k-var i)
flip Payload (i , h , k) = i , k , h
chain Payload (i , h , m) (j , n , k) with unique m n
... | refl = i , h , k
reduct Payload p (i , h , k) = i , D.later h p , k
old Payload e (i , h , k) = i , D.normal (λ ()) e h , k
wait Payload p (i , h , k) = i , H.must p h , k

infix 4 _⊆_
_⊆_ : Rel V → Rel V → Set
X ⊆ Y = ∀ {t u} → eq X t u → eq Y t u

-- A dependent family must allow transport between equivalent
-- arguments. Reversing the argument comparison supplies the converse.
Family : (X : Rel V) → (KTm V → Rel V) → Set
Family X Y = ∀ {x y} → eq X x y → Y x ⊆ Y y

module Dep (X : Rel V) (Y : KTm V → Rel V) (resp : Family X Y) where
  Fn : Rel V
  eq Fn f g = ∀ {x y} → eq X x y → eq (Y x) (k-app f x) (k-app g y)
  flip Fn h e = resp (flip X e) (flip (Y _) (h (flip X e)))
  chain Fn h k e = chain (Y _) (h (self X e)) (k e)
  reduct Fn p h e = reduct (Y _) (inside ap₁ p) (h e)
  old Fn p h e = old (Y _) (G.apps p J.same) (h e)
  wait Fn p h e = wait (Y _) (H.app p) (h e)

  Pair : Rel V
  eq Pair t u = eq X (k-fst t) (k-fst u) × eq (Y (k-fst t)) (k-snd t) (k-snd u)
  flip Pair {x} (p , q) = flip X p , resp p (flip (Y (k-fst x)) q)
  chain Pair {x} (p , q) (l , r) =
    chain X p l , chain (Y (k-fst x)) q (resp (flip X p) r)
  reduct Pair {x} p (h , k) = reduct X (inside pr₁ p) h ,
    resp (flip X (reduct X (inside pr₁ p) (self X h))) (reduct (Y (k-fst x)) (inside pr₂ p) k)
  old Pair {y = y} p (h , k) = old X (G.respect K.pr₁ p) h ,
    resp (flip X (old X (G.respect K.pr₁ p) (self X h))) (old (Y (k-fst y)) (G.respect K.pr₂ p) k)
  wait Pair {y = y} p (h , k) = wait X (H.first p) h ,
    resp (flip X (wait X (H.first p) (self X h))) (wait (Y (k-fst y)) (H.second p) k)

infixr 12 _⇒_
_⇒_ : Rel V → Rel V → Rel V
X ⇒ Y = Dep.Fn X (λ _ → Y) (λ _ h → h)

-- Exact behavior of a reader at EVERY result relation. Only the
-- index must be stable. The projected payload may itself be a function.
expand : (X : Rel V) → Stable r → eq X t u → eq X (R r t) u
expand X h = wait X (H.reader h)

contract : (X : Rel V) → Stable r → eq X (R r t) u → eq X t u
contract X h = reduct X (D.reach (h done))

delayed : (X : Rel V) → eq X t u → eq (Unit ⇒ X) (delay t) (constant u)
delayed X h (r , _) = both X D.expose D.ignore (expand X r h)

required : (X : Rel V) → eq (Unit ⇒ X) (delay t) (constant u) → eq X t u
required X h = contract X D.point
  (both X (J.back D.expose) (J.back D.ignore) (h (D.point , D.point)))

-- Unit eta for behavior, with the domain premise visible.
-- No equality of program texts is inferred.
sample : (X : Rel V) → eq (Unit ⇒ X) f g → eq X (k-app f k-unit) (k-app g k-unit)
sample X h = h (D.point , D.point)

compare : (X : Rel V) → eq (Unit ⇒ X) f f → eq (Unit ⇒ X) g g →
          eq X (k-app f k-unit) (k-app g k-unit) → eq (Unit ⇒ X) f g
compare X p q h (l , r) =
  chain X (p (l , D.point)) (chain X h (q (D.point , r)))

law : (X : Rel V) → eq (Unit ⇒ X) f f → eq (Unit ⇒ X) f (constant (k-app f k-unit))
law X h (l , _) = both X J.same D.ignore (h (l , D.point))

section : (X : Rel V) → eq X t u → eq (Unit ⇒ X) (constant t) (constant u)
section X h _ = both X D.ignore D.ignore h

-- A constant is an exact behavioral representative whenever
-- the single point evaluation has its proposed class.
classify : (X : Rel V) → eq (Unit ⇒ X) f f → eq X (k-app f k-unit) t →
           eq (Unit ⇒ X) f (constant t)
classify X p h (l , _) = both X J.same D.ignore (chain X (p (l , D.point)) h)

only : (X : Rel V) → eq (Unit ⇒ X) f (constant t) → eq X (k-app f k-unit) t
only X h = both X J.same (J.back D.ignore) (sample X h)

-- A unary premise suffices even at a higher result type.
admit : (X : Rel V) → (∀ r → Stable r → eq X (k-app f r) (k-app f k-unit)) →
       eq (Unit ⇒ X) f f
admit X h (p , q) = chain X (h _ p) (flip X (h _ q))
