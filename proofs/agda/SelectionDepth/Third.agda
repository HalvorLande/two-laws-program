{-# OPTIONS --safe --without-K #-}

module SelectionDepth.Third where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)

-- Each of the last three layers exports one permutation. The new layer
-- must respect their joint composite. Both sides of the comparison are
-- fixed. This rule lies outside the open-box grammar of C_ext.

data Point : Set where
  one two three : Point

record Perm : Set where
  constructor perm
  field
    act undo : Point → Point
    cancel : ∀ x → undo (act x) ≡ x
    restore : ∀ x → act (undo x) ≡ x
open Perm

id : Perm
id = perm (λ x → x) (λ x → x) (λ x → refl) (λ x → refl)

private
  sym : ∀ {x y : Point} → x ≡ y → y ≡ x
  sym refl = refl

  trans : ∀ {x y z : Point} → x ≡ y → y ≡ z → x ≡ z
  trans refl q = q

  cong : ∀ (f : Point → Point) {x y} → x ≡ y → f x ≡ f y
  cong f refl = refl

inverse : Perm → Perm
inverse f = perm (undo f) (act f) (restore f) (cancel f)

infixr 6 _∙_
_∙_ : Perm → Perm → Perm
act (a ∙ b) x = act a (act b x)
undo (a ∙ b) x = undo b (undo a x)
cancel (a ∙ b) x = trans (cong (undo b) (cancel a (act b x))) (cancel b x)
restore (a ∙ b) x = trans (cong (act a) (restore b (undo a x))) (restore a x)

Legal : Perm → Perm → Perm → Perm → Set
Legal a b c f = ∀ x → act (f ∙ a ∙ b ∙ c) x ≡ act (a ∙ b ∙ c ∙ f) x

-- Every pair of old exports admits every proposal under some completion.
-- Choose the remaining export so that the joint composite is the identity.
private
  central : ∀ a b c f → (∀ x → act (a ∙ b ∙ c) x ≡ x) → Legal a b c f
  central a b c f e x = trans (cong (act f) (e x)) (sym (e (act f x)))

complete-first : ∀ b c f → Σ Perm (λ a → Legal a b c f)
complete-first b c f = inverse (b ∙ c) , central (inverse (b ∙ c)) b c f (cancel (b ∙ c))

complete-second : ∀ a c f → Σ Perm (λ b → Legal a b c f)
complete-second a c f = (inverse a ∙ inverse c) , central a (inverse a ∙ inverse c) c f
  (λ x → trans (cong (act a) (cong (undo a) (cancel c x))) (restore a x))

complete-third : ∀ a b f → Σ Perm (λ c → Legal a b c f)
complete-third a b f = inverse (a ∙ b) , central a b (inverse (a ∙ b)) f (restore (a ∙ b))

-- A proposal legal at three identities can be blocked by changing
-- any one export. The two transpositions fail to commute at one.
private
  exchange₁₂ exchange₂₃ : Point → Point
  exchange₁₂ one = two
  exchange₁₂ two = one
  exchange₁₂ three = three
  exchange₂₃ one = one
  exchange₂₃ two = three
  exchange₂₃ three = two

s t : Perm
s = perm exchange₁₂ exchange₁₂ twice twice
  where
  twice : ∀ x → exchange₁₂ (exchange₁₂ x) ≡ x
  twice one = refl
  twice two = refl
  twice three = refl
t = perm exchange₂₃ exchange₂₃ twice twice
  where
  twice : ∀ x → exchange₂₃ (exchange₂₃ x) ≡ x
  twice one = refl
  twice two = refl
  twice three = refl

data Empty : Set where

private
  apart : two ≡ three → Empty
  apart ()

baseline : Legal id id id s
baseline x = refl

reject-first : Legal t id id s → Empty
reject-first p = apart (p one)

reject-second : Legal id t id s → Empty
reject-second p = apart (p one)

reject-third : Legal id id t s → Empty
reject-third p = apart (p one)

-- Even allowing each predicate to inspect the entire proposal, no
-- conjunction of pair predicates without shared auxiliary data is exact.
no-pair-factorization :
  (AB AC BC : Perm → Perm → Perm → Set) →
  (∀ a b c f → Legal a b c f → AB a b f) →
  (∀ a b c f → Legal a b c f → AC a c f) →
  (∀ a b c f → Legal a b c f → BC b c f) →
  (∀ a b c f → AB a b f → AC a c f → BC b c f → Legal a b c f) →
  Empty
no-pair-factorization AB AC BC ab ac bc combine
  with complete-third t id s | complete-second t id s | complete-first id id s
... | c , p | b , q | a , r =
  reject-first (combine t id id s (ab t id c s p) (ac t b id s q) (bc a id id s r))

-- Decide the comparison by testing the three points.
data Dec (A : Set) : Set where
  yes : A → Dec A
  no : (A → Empty) → Dec A

private
  same? : ∀ x y → Dec (_≡_ {A = Point} x y)
  same? one one = yes refl
  same? two two = yes refl
  same? three three = yes refl
  same? one two = no (λ ())
  same? one three = no (λ ())
  same? two one = no (λ ())
  same? two three = no (λ ())
  same? three one = no (λ ())
  same? three two = no (λ ())

  all? : (P : Point → Set) → (∀ x → Dec (P x)) → Dec (∀ x → P x)
  all? P d with d one | d two | d three
  ... | no n | _ | _ = no (λ p → n (p one))
  ... | _ | no n | _ = no (λ p → n (p two))
  ... | _ | _ | no n = no (λ p → n (p three))
  ... | yes p | yes q | yes r = yes (λ { one → p ; two → q ; three → r })

legal? : ∀ a b c f → Dec (Legal a b c f)
legal? a b c f = all? (λ x → act (f ∙ a ∙ b ∙ c) x ≡ act (a ∙ b ∙ c ∙ f) x)
                       (λ x → same? _ _)

-- Prefer the oldest of the three active exports, with identity as fallback.
choose : ∀ a b c → Σ Perm (Legal a b c)
choose a b c with legal? a b c a
... | yes p = a , p
... | no _ = id , (λ x → refl)

preferred : fst (choose s id id) ≡ s
preferred = refl

fallback : fst (choose s t id) ≡ id
fallback = refl

-- These indices describe the current window. The previous history
-- remains a subterm of every extension.
data History : Perm → Perm → Perm → Set where
  seed : ∀ a b c → History a b c
  append : ∀ {a b c} → History a b c → (f : Perm) → Legal a b c f → History b c f

advance : ∀ {a b c} → History a b c → History b c (fst (choose a b c))
advance {a} {b} {c} h = append h _ (snd (choose a b c))

-- All previous history is retained. The only inputs to the checker
-- and to the choice are the public indices a, b, c and the proposal.
module Prefix where
  record Past : Set where
    constructor past
    field
      a b c : Perm
      log : History a b c

  Options : Past → Set
  Options (past a b c _) = Σ Perm (Legal a b c)

  Step = Σ Past Options

  extend : Past → Step
  extend p@(past a b c _) = p , choose a b c

  retains : ∀ p → fst (extend p) ≡ p
  retains (past _ _ _ _) = refl

  integrate : Step → Past
  integrate (past a b c h , f , proof) = past b c f (append h f proof)

  -- Even if a step is required, every predicate of the prior history
  -- that holds on all extensible prefixes already holds on all prefixes.
  conservative : (P : Past → Set) → ((w : Step) → P (fst w)) → ∀ p → P p
  conservative P all p@(past _ _ _ _) = all (extend p)

-- A closed equation can also be redundant. If the same f already
-- respects every factor, the composite adds no new test.
Commutes : Perm → Perm → Set
Commutes f g = ∀ x → act f (act g x) ≡ act g (act f x)

from-individual : ∀ a b c f → Commutes f a → Commutes f b → Commutes f c →
                  Legal a b c f
from-individual a b c f pa pb pc x =
  trans (pa (act b (act c x)))
        (cong (act a) (trans (pb (act c x)) (cong (act b) (pc x))))

-- Stronger requirement: every fixed lower proposal f must lift, too.
-- Retain a public isomorphism h between the two prescribed composites.
-- A uniform lift exists, but there are distinguishable alternatives.
module Comparison where
  Valid : Perm → Perm → Perm → Perm → Perm → Set
  Valid a b c f h = ∀ x →
    act (h ∙ f ∙ a ∙ b ∙ c) x ≡ act (a ∙ b ∙ c ∙ f ∙ h) x

  Witness : Perm → Perm → Perm → Perm → Set
  Witness a b c f = Σ Perm (Valid a b c f)

  lift : ∀ a b c f → Witness a b c f
  lift a b c f = inverse f , λ x →
    trans (cancel f (act (a ∙ b ∙ c) x))
          (sym (cong (act (a ∙ b ∙ c)) (restore f x)))

  -- Fixing h to identity specializes the relation to the original
  -- three-site test, so no conjunction of pair tests suffices here.
  identity-case : ∀ a b c f → Valid a b c f id ≡ Legal a b c f
  identity-case _ _ _ _ = refl

  Sample = Witness id id id id

  first second : Sample
  first = id , (λ _ → refl)
  second = s , (λ _ → refl)

  read : Sample → Point
  read w = act (fst w) one

  distinct : read first ≡ read second → Empty
  distinct ()

  no-contraction : Σ Sample (λ w → (v : Sample) → w ≡ v) → Empty
  no-contraction (w , paths) =
    distinct (trans (sym (at-one (paths first))) (at-one (paths second)))
    where
    at-one : ∀ {v} → w ≡ v → read w ≡ read v
    at-one refl = refl

-- A second example tests even a seal that supplies natural comparison
-- data on every pair. The public requirement is equality of the two
-- prescribed three-site pastings. The calculation is at component level.
module ClosedCube where
  -- Arrows of the one-object groupoid B(F₂²) compose by addition.
  data Bit : Set where off on : Bit
  data V : Set where vec : Bit → Bit → V

  _⊻_ : Bit → Bit → Bit
  off ⊻ b = b
  on ⊻ off = on
  on ⊻ on = off

  infixl 6 _+ᵥ_
  _+ᵥ_ : V → V → V
  vec x y +ᵥ vec u v = vec (x ⊻ u) (y ⊻ v)

  z e : V
  z = vec off off
  e = vec on off

  -- Each old site exports either identity or coordinate exchange.
  T : Bit → V → V
  T off p = p
  T on (vec x y) = vec y x

  additive : ∀ i p q → T i (p +ᵥ q) ≡ T i p +ᵥ T i q
  additive off p q = refl
  additive on (vec _ _) (vec _ _) = refl

  private
    commute : ∀ a b → a ⊻ b ≡ b ⊻ a
    commute off off = refl
    commute off on = refl
    commute on off = refl
    commute on on = refl

    swap-order : ∀ i j p → T i (T j p) ≡ T j (T i p)
    swap-order off j p = refl
    swap-order on off p = refl
    swap-order on on p = refl

    plus-comm : ∀ p q → p +ᵥ q ≡ q +ᵥ p
    plus-comm (vec x y) (vec u v) rewrite commute x u | commute y v = refl

  -- Every proposed component v gives a natural comparison Ti Tj ⇒ Tj Ti.
  natural : ∀ i j v p → v +ᵥ T i (T j p) ≡ T j (T i p) +ᵥ v
  natural i j v p rewrite swap-order i j p = plus-comm v (T j (T i p))

  -- Words denote composition, leftmost functor outermost. Left whiskering
  -- acts by T, right whiskering leaves the component unchanged.
  -- The two sides paste 123→213→231→321 and 123→132→312→321.
  Cube : Bit → Bit → Bit → V → V → V → Set
  Cube i j k v₁₂ v₁₃ v₂₃ =
    v₁₂ +ᵥ T j v₁₃ +ᵥ v₂₃ ≡ T i v₂₃ +ᵥ v₁₃ +ᵥ T k v₁₂

  fixes-zero : ∀ b → T b z ≡ z
  fixes-zero off = refl
  fixes-zero on = refl

  zero-works : ∀ i j k → Cube i j k z z z
  zero-works i j k rewrite fixes-zero i | fixes-zero j | fixes-zero k = refl

  -- Hold all pair comparisons fixed. The cube closes exactly at even parity.
  Fixed : Bit → Bit → Bit → Set
  Fixed i j k = Cube i j k e e e

  even : ∀ i j k → Fixed i j k → (i ⊻ j) ≡ k
  even off off off _ = refl
  even off off on ()
  even off on off ()
  even off on on _ = refl
  even on off off ()
  even on off on _ = refl
  even on on off _ = refl
  even on on on ()

  fill-last : ∀ i j → Fixed i j (i ⊻ j)
  fill-last off off = refl
  fill-last off on = refl
  fill-last on off = refl
  fill-last on on = refl

  fill-middle : ∀ i k → Fixed i (i ⊻ k) k
  fill-middle off off = refl
  fill-middle off on = refl
  fill-middle on off = refl
  fill-middle on on = refl

  fill-first : ∀ j k → Fixed (j ⊻ k) j k
  fill-first off off = refl
  fill-first off on = refl
  fill-first on off = refl
  fill-first on on = refl

  data Void : Set where

  blocked : Fixed on off off → Void
  blocked ()

  -- Even after specializing all pair predicates to this one proposal,
  -- their conjunction cannot detect the inconsistent closed boundary.
  no-pairs :
    (AB AC BC : Bit → Bit → Set) →
    (∀ i j k → Fixed i j k → AB i j) →
    (∀ i j k → Fixed i j k → AC i k) →
    (∀ i j k → Fixed i j k → BC j k) →
    (∀ i j k → AB i j → AC i k → BC j k → Fixed i j k) →
    Void
  no-pairs AB AC BC ab ac bc join = blocked (join on off off
    (ab on off on (fill-last on off))
    (ac on on off (fill-middle on off))
    (bc off off off (fill-first off off)))

  -- Same equation with exactly the last face left free. For left
  -- route L and right prefix R, solve L = R + u for the missing u.
  private
    twice-bit : ∀ x y → x ⊻ (x ⊻ y) ≡ y
    twice-bit off _ = refl
    twice-bit on off = refl
    twice-bit on on = refl

    twice : ∀ p q → p +ᵥ (p +ᵥ q) ≡ q
    twice (vec x y) (vec u v) rewrite twice-bit x u | twice-bit y v = refl

  face : V → V → V
  face L R = R +ᵥ L

  fills : ∀ L R → L ≡ R +ᵥ face L R
  fills L R rewrite twice R L = refl

  unique-face : ∀ L R u → L ≡ R +ᵥ u → face L R ≡ u
  unique-face .(R +ᵥ u) R u refl = twice R u

  -- In the blocked case the computable face and the prescribed
  -- whiskering of the old comparison are different public arrows.
  required : face (e +ᵥ T off e +ᵥ e) (T on e +ᵥ e) ≡ vec off on
  required = refl

  prescribed : T off e ≡ vec on off
  prescribed = refl
