{-# OPTIONS --safe --without-K #-}

module Wall1.Commitment where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.SelfContainmentGenerativity
  using (⊥; ⊥-elim; ¬_; ⊤; tt; _×_; _,_; _⊎_; inl; inr; cong; sym; trans; subst
        ; _≤_; z≤n; s≤s; ≤-refl; Fin; fzero; fsuc; fsuc-inj
        ; strict-enlargement-fin; Injective; Iso; iso; iso-to-inj)
open import Wall1.Marginal using (Dec; Productive; _⊑_)
open Iso

-- Offer and Legal describe what can be submitted and executed at h.
-- The decision uses h and the submitted offer, with no future input.
-- This is neither a size bound on h nor an algorithm for choosing an
-- offer. Legal can include a separately justified selection judgment.
-- Holds tracks commitments, not current permissions. The latter can
-- become more or less restrictive after integration.
record System : Set₁ where
  field
    H : Set
    Offer : H → Set
    Legal : (h : H) → Offer h → Set
    decide : (h : H) (x : Offer h) → Dec (Legal h x)

  A : H → Set
  A h = Σ (Offer h) (Legal h)

  field
    I : (h : H) → A h → H
    Fact : Set
    Holds : H → Fact → Set
    keep : (h : H) (a : A h) (f : Fact) → Holds h f → Holds (I h a) f

open System

Strict : System → Set
Strict S = (h : H S) (a : A S h) → Productive (Holds S h) (Holds S (I S h a))

-- Isomorphisms act on legal acts, not on every rejected raw spelling.
-- Facts are transported with the presentation. Preserve and reflect
-- concern truth, without identifying proof objects.
record Recoding (S T : System) : Set where
  field
    state : Iso (H S) (H T)
    act : (h : H S) → Iso (A S h) (A T (to state h))
    square : (h : H S) (a : A S h) → to state (I S h a) ≡ I T (to state h) (to (act h) a)
    facts : Iso (Fact S) (Fact T)
    preserve : (h : H S) (f : Fact S) → Holds S h f → Holds T (to state h) (to facts f)
    reflect : (h : H S) (f : Fact S) → Holds T (to state h) (to facts f) → Holds S h f

open Recoding

private
  variable
    S T U : System
    X Y Z : Set
    n : Nat

  ident : Iso X X
  ident = iso (λ x → x) (λ x → x) (λ _ → refl) (λ _ → refl)

  undo : Iso X Y → Iso Y X
  undo e = iso (from e) (to e) (from-to e) (to-from e)

  together : Iso X Y → Iso Y Z → Iso X Z
  together e d = iso (λ x → to d (to e x)) (λ z → from e (from d z))
    (λ z → trans (cong (to d) (to-from e (from d z))) (to-from d z))
    (λ x → trans (cong (from e) (from-to d (to e x))) (from-to e x))

  change : (P : X → Set) {x y : X} → x ≡ y → Iso (P x) (P y)
  change P refl = ident

  natural : (P : X → Set) (f : (x : X) → P x → Y)
    {x y : X} (p : x ≡ y) (u : P x) → f y (to (change P p) u) ≡ f x u
  natural P f refl u = refl

-- Horizontal arrows. Their interaction with any integration step is
-- the square. No equality of recoding records or of square proofs is
-- required. Units and associativity on forward operations are pointwise.
same : (S : System) → Recoding S S
state (same S) = ident
act (same S) h = ident
square (same S) h a = refl
facts (same S) = ident
preserve (same S) h f p = p
reflect (same S) h f p = p

compose : Recoding S T → Recoding T U → Recoding S U
state (compose r s) = together (state r) (state s)
act (compose r s) h = together (act r h) (act s (to (state r) h))
square (compose r s) h a = trans (cong (to (state s)) (square r h a))
                                  (square s (to (state r) h) (to (act r h) a))
facts (compose r s) = together (facts r) (facts s)
preserve (compose r s) h f p =
  preserve s (to (state r) h) (to (facts r) f) (preserve r h f p)
reflect (compose r s) h f p =
  reflect r h f (reflect s (to (state r) h) (to (facts r) f) p)

inverse : Recoding S T → Recoding T S
state (inverse r) = undo (state r)
act (inverse {T = T} r) k =
  together (change (A T) (sym (to-from (state r) k))) (undo (act r (from (state r) k)))
square (inverse {S} {T} r) k b = iso-to-inj i
  (trans (to-from i (I T k b))
    (sym (trans (square r h a)
      (trans (cong (I T (to i h)) (to-from (act r h) v))
             (natural (A T) (I T) p b)))))
  where
  i = state r
  h = from i k
  p = sym (to-from i k)
  v = to (change (A T) p) b
  a = from (act r h) v
facts (inverse r) = undo (facts r)
preserve (inverse {T = T} r) k f p = reflect r h g
  (subst (λ t → Holds T t (to (facts r) g)) (sym (to-from (state r) k))
    (subst (Holds T k) (sym (to-from (facts r) f)) p))
  where
  h = from (state r) k
  g = from (facts r) f
reflect (inverse {T = T} r) k f p =
  subst (Holds T k) (to-from (facts r) f)
    (subst (λ t → Holds T t (to (facts r) g)) (to-from (state r) k)
      (preserve r h g p))
  where
  h = from (state r) k
  g = from (facts r) f

-- Vertical arrows. A derivation lists its actual admissibility witnesses.
module Reach where
  data Steps (S : System) : Nat → H S → H S → Set where
    stop : ∀ {h} → Steps S zero h h
    step : ∀ {n h k} (a : A S h) → Steps S n (I S h a) k → Steps S (suc n) h k

  persist : {h k : H S} → Steps S n h k → Holds S h ⊑ Holds S k
  persist stop f u = u
  persist {S} {h = h} (step a t) f u = persist t f (keep S h a f u)

  run : (r : Recoding S T) {h k : H S} → Steps S n h k →
         Steps T n (to (state r) h) (to (state r) k)
  run r stop = stop
  run {T = T} r {h} {k} (step {n} a t) = step (to (act r h) a)
    (subst (λ x → Steps T n x (to (state r) k)) (square r h a) (run r t))

  -- Reversibility of the *change of presentation* for any finite history.
  -- Forward and reverse simulations preserve endpoints and length,
  -- without collapsing distinct derivations between the same endpoints.
  back : (r : Recoding S T) {h k : H S} →
          Steps T n (to (state r) h) (to (state r) k) → Steps S n h k
  back {S} {n = n} r {h} {k} t =
    subst (Steps S n h) (from-to i k)
      (subst (λ x → Steps S n x (from i (to i k))) (from-to i h) (run (inverse r) t))
    where i = state r

  new : Strict S → {h k : H S} → Steps S (suc n) h k → Productive (Holds S h) (Holds S k)
  new strict {h} (step a t) with strict h a
  ... | f , sealed , missing = f , persist t f sealed , missing

  redistribute : (r : Recoding S T) {h k : H S} → Productive (Holds S h) (Holds S k) →
    Productive (Holds T (to (state r) h)) (Holds T (to (state r) k))
  redistribute r {h} {k} (f , after , absent) =
    to (facts r) f , preserve r k f after , (λ u → absent (reflect r h f u))

  strict-under-recoding : Recoding S T → Strict S → Strict T
  strict-under-recoding {S} {T} r strict k b =
    adjust (from (state r) k) (from (state r) (I T k b))
      (to-from (state r) k) (to-from (state r) (I T k b))
      (new strict (run (inverse r) (step b stop)))
    where
    adjust : (h l : H S) → to (state r) h ≡ k → to (state r) l ≡ I T k b →
      Productive (Holds S h) (Holds S l) → Productive (Holds T k) (Holds T (I T k b))
    adjust h l e d w with redistribute r {h} {l} w
    ... | f , p , q = f , subst (λ x → Holds T x f) d p ,
      (λ u → q (subst (λ x → Holds T x f) (sym e) u))

  -- Returning by further legal steps and merely computing an old
  -- description of the state are different tests.
  irreversible : Strict S → {h k : H S} {m : Nat} →
    Steps S (suc n) h k → ¬ Steps S m k h
  irreversible strict t u with new strict t
  ... | f , p , q = q (persist u f p)

  distinct : Strict S → {h k : H S} → Steps S (suc n) h k → ¬ (h ≡ k)
  distinct {S} strict t e with new strict t
  ... | f , p , q = q (subst (λ x → Holds S x f) (sym e) p)

-- What if the alleged return can rename the facts? It suffices to rule
-- out a translator taking every final fact to a distinct initial one.
-- We need either stable marks or a bound preventing a Hilbert-hotel
-- rearrangement. The finite certificate is on the initial state alone.
module Observation (S : System) where
  open Reach

  record Readback (k h : H S) : Set where
    field
      rename : Fact S → Fact S
      apart : Injective rename
      truth : (f : Fact S) → Holds S k f → Holds S h (rename f)

  open Readback

  unchanged : {h k : H S} → Strict S → Steps S (suc n) h k →
    (b : Readback k h) → ((f : Fact S) → rename b f ≡ f) → ⊥
  unchanged {h = h} strict t b fixed with new strict t
  ... | f , p , q = q (subst (Holds S h) (fixed f) (truth b f p))

  record Finite (h : H S) : Set where
    field
      count : Nat
      mark : Fin count → Fact S
      separate : Injective mark
      present : (i : Fin count) → Holds S h (mark i)
      covers : (f : Fact S) → Holds S h f → Σ (Fin count) (λ i → mark i ≡ f)

  impossible : ∀ {m} → ¬ (suc m ≤ m)
  impossible (s≤s p) = impossible p

  finite : {h k : H S} → Strict S → Steps S (suc n) h k →
           Finite h → ¬ Readback k h
  finite {h = h} {k} strict t bounded b with new strict t
  ... | f , p , q = impossible (strict-enlargement-fin image inject (fst w) missed)
    where
    open Finite bounded
    index : (i : Fin count) → Σ (Fin count) (λ j → mark j ≡ rename b (mark i))
    index i = covers (rename b (mark i)) (truth b (mark i) (persist t (mark i) (present i)))
    image : Fin count → Fin count
    image i = fst (index i)
    inject : Injective image
    inject {x} {y} eq = separate (apart b
      (trans (sym (snd (index x))) (trans (cong mark eq) (snd (index y)))))
    w = covers (rename b f) (truth b f p)
    missed : (i : Fin count) → ¬ (image i ≡ fst w)
    missed i eq = q (subst (Holds S h)
       (apart b (trans (sym (snd (index i))) (trans (cong mark eq) (snd w)))) (present i))

  -- Even if the destination is reached by an actual recoding of the
  -- source (possibly followed by renaming it again), it cannot be a
  -- proper descendant under the finite support hypothesis.
  from-recoding : {h k : H S} (r : Recoding S S) → to (state r) k ≡ h → Readback k h
  rename (from-recoding r e) = to (facts r)
  apart (from-recoding r e) = iso-to-inj (facts r)
  truth (from-recoding {k = k} r e) f p =
    subst (λ h → Holds S h (to (facts r) f)) e (preserve r k f p)

  no-return : {h k : H S} → Strict S → Steps S (suc n) h k →
    Finite h → (r : Recoding S S) → ¬ (to (state r) k ≡ h)
  no-return strict t bound r eq = finite strict t bound (from-recoding r eq)

  -- Stable distinguishing predicates survive any common future. This
  -- is a sufficient fork criterion, independent of finite support.
  fork : {h k l : H S} {m : Nat} (f : Fact S) →
    Holds S h f → ((l' : H S) (j : Nat) → Steps S j k l' → ¬ Holds S l' f) →
    Steps S n h l → ¬ Steps S m k l
  fork f p stays-out t u = stays-out _ _ u (persist t f p)

-- A discrete, indefinitely extensible example. Each act records a bit
-- at the next unused index. No future convergence of incompatible forks.
-- These are stipulated acts, not an extraction from a founding boundary.
module Tape where
  open Reach

  data Word : Set where
    empty : Word
    add : Bool → Word → Word

  depth : Word → Nat
  depth empty = zero
  depth (add b h) = suc (depth h)

  Mark = Nat × Bool

  seen : Word → Mark → Set
  seen empty f = ⊥
  seen (add b h) f = ((depth h , b) ≡ f) ⊎ seen h f

  model : System
  H model = Word
  Offer model _ = Bool
  Legal model _ _ = ⊤
  decide model _ _ = inl tt
  I model h a = add (fst a) h
  Fact model = Mark
  Holds model = seen
  keep model h a f = inr

  before : ∀ {i j} → i ≤ j → i ≤ suc j
  before z≤n = z≤n
  before (s≤s p) = s≤s (before p)

  old : (h : Word) {i : Nat} {b : Bool} → seen h (i , b) → suc i ≤ depth h
  old empty ()
  old (add _ h) (inl refl) = ≤-refl
  old (add _ h) (inr p) = before (old h p)

  fresh : (h : Word) (b : Bool) → ¬ seen h (depth h , b)
  fresh h b p = Observation.impossible model (old h p)

  strict : Strict model
  strict h (b , tt) = (depth h , b) , inl refl , fresh h b

  -- Both branches can be integrated and iterated to every finite depth.
  post : (h : Word) (b : Bool) → Steps model 1 h (add b h)
  post h b = step (b , tt) stop

  live : (h : Word) (n : Nat) → Σ Word (λ k → Steps model n h k)
  live h zero = h , stop
  live h (suc n) with live (add true h) n
  ... | k , t = k , step (true , tt) t

  -- There is even a computable left inverse for each transition.
  -- Its use cannot be justified as an admissible path of integration.
  previous : Word → Word
  previous empty = empty
  previous (add _ h) = h

  read-old : (h : Word) (b : Bool) → previous (add b h) ≡ h
  read-old h b = refl

  blocked : (h : Word) (b : Bool) → ¬ Steps model n (add b h) h
  blocked h b = irreversible strict (post h b)

  -- Certified finite support, with one index for each event.
  open Observation model using (Finite; no-return)
  open Finite

  marks : (h : Word) → Fin (depth h) → Mark
  marks (add b h) fzero = depth h , b
  marks (add b h) (fsuc i) = marks h i

  all-seen : (h : Word) (i : Fin (depth h)) → seen h (marks h i)
  all-seen (add b h) fzero = inl refl
  all-seen (add b h) (fsuc i) = inr (all-seen h i)

  distinct-marks : (h : Word) → Injective (marks h)
  distinct-marks (add b h) {fzero} {fzero} e = refl
  distinct-marks (add b h) {fzero} {fsuc j} e =
    ⊥-elim (fresh h b (subst (seen h) (sym e) (all-seen h j)))
  distinct-marks (add b h) {fsuc i} {fzero} e =
    ⊥-elim (fresh h b (subst (seen h) e (all-seen h i)))
  distinct-marks (add b h) {fsuc i} {fsuc j} e = cong fsuc (distinct-marks h e)

  finite : (h : Word) → Finite h
  count (finite h) = depth h
  mark (finite h) = marks h
  separate (finite h) = distinct-marks h
  present (finite h) = all-seen h
  covers (finite empty) _ ()
  covers (finite (add _ _)) _ (inl e) = fzero , e
  covers (finite (add _ h)) f (inr p) with covers (finite h) f p
  ... | i , e = fsuc i , e

  stable : {h k : Word} → Steps model (suc n) h k →
           (r : Recoding model model) → ¬ (to (state r) k ≡ h)
  stable {h = h} t = no-return strict t (finite h)

  unique-bit : (h : Word) {i : Nat} {b c : Bool} →
               seen h (i , b) → seen h (i , c) → b ≡ c
  unique-bit empty ()
  unique-bit (add _ h) (inl refl) (inl e) = cong _×_.proj₂ e
  unique-bit (add _ h) (inl refl) (inr p) = ⊥-elim (fresh h _ p)
  unique-bit (add _ h) (inr p) (inl refl) = ⊥-elim (fresh h _ p)
  unique-bit (add _ h) (inr p) (inr q) = unique-bit h p q

  -- Forks over fixed bit labels. Relabeling one branch in isolation
  -- can identify the pictures but does not keep the shared reference.
  unjoinable : {h k : Word} {m : Nat} →
    Steps model n (add false h) k → ¬ Steps model m (add true h) k
  unjoinable {h = h} {k} t u = absurd (unique-bit k
    (persist t (depth h , false) (inl refl)) (persist u (depth h , true) (inl refl)))
    where
    absurd : false ≡ true → ⊥
    absurd ()

  module Rename (e : Iso Bool Bool) where
    recolor : (Bool → Bool) → Word → Word
    recolor f empty = empty
    recolor f (add b h) = add (f b) (recolor f h)

    undo-color : (f g : Bool → Bool) → ((b : Bool) → f (g b) ≡ b) →
                 (h : Word) → recolor f (recolor g h) ≡ h
    undo-color f g law empty = refl
    undo-color f g law (add b h) = trans
      (cong (λ x → add x (recolor f (recolor g h))) (law b))
      (cong (add b) (undo-color f g law h))

    position : (h : Word) → depth (recolor (to e) h) ≡ depth h
    position empty = refl
    position (add _ h) = cong suc (position h)

    labels : Iso Mark Mark
    to labels (i , b) = i , to e b
    from labels (i , b) = i , from e b
    to-from labels (i , b) = cong (λ x → i , x) (to-from e b)
    from-to labels (i , b) = cong (λ x → i , x) (from-to e b)

    at-front : (h : Word) (b : Bool) →
        (depth (recolor (to e) h) , to e b) ≡ to labels (depth h , b)
    at-front h b = cong (λ i → i , to e b) (position h)

    forward : (h : Word) (f : Mark) → seen h f → seen (recolor (to e) h) (to labels f)
    forward empty f ()
    forward (add b h) f (inl p) = inl (trans (at-front h b) (cong (to labels) p))
    forward (add b h) f (inr p) = inr (forward h f p)

    backward : (h : Word) (f : Mark) → seen (recolor (to e) h) (to labels f) → seen h f
    backward empty f ()
    backward (add b h) f (inl p) = inl (iso-to-inj labels (trans (sym (at-front h b)) p))
    backward (add b h) f (inr p) = inr (backward h f p)

    rename : Recoding model model
    state rename = iso (recolor (to e)) (recolor (from e))
      (undo-color _ _ (to-from e)) (undo-color _ _ (from-to e))
    act rename h = iso (λ a → to e (fst a) , tt) (λ a → from e (fst a) , tt)
      (λ a → cong (λ x → x , tt) (to-from e (fst a)))
      (λ a → cong (λ x → x , tt) (from-to e (fst a)))
    square rename h a = refl
    facts rename = labels
    preserve rename = forward
    reflect rename = backward

-- Local discreteness via decidable equality and a constant choice
  -- function on each path type. No use of a global UIP rule.
  top : Word → Bool
  top empty = false
  top (add b _) = b

  bits : (b c : Bool) → Dec (b ≡ c)
  bits false false = inl refl
  bits true true = inl refl
  bits false true = inr (λ ())
  bits true false = inr (λ ())

  equal : (u v : Word) → Dec (u ≡ v)
  equal empty empty = inl refl
  equal empty (add _ _) = inr (λ ())
  equal (add _ _) empty = inr (λ ())
  equal (add b h) (add c k) with bits b c | equal h k
  ... | inl refl | inl refl = inl refl
  ... | inr p | _ = inr (λ e → p (cong top e))
  ... | _ | inr q = inr (λ e → q (cong previous e))

  choose : (u v : Word) → u ≡ v → u ≡ v
  choose u v e with equal u v
  ... | inl p = p
  ... | inr q = ⊥-elim (q e)

  fixed : (u v : Word) (e d : u ≡ v) → choose u v e ≡ choose u v d
  fixed u v e d with equal u v
  ... | inl p = refl
  ... | inr q = ⊥-elim (q e)

  left : {u v : Word} (p : u ≡ v) → trans (sym p) p ≡ refl
  left refl = refl

  recover : (u v : Word) (p : u ≡ v) → trans (sym (choose u u refl)) (choose u v p) ≡ p
  recover u .u refl = left (choose u u refl)

  discrete : (u v : Word) (e d : u ≡ v) → e ≡ d
  discrete u v e d = trans (sym (recover u v e))
    (trans (cong (trans (sym (choose u u refl))) (fixed u v e d)) (recover u v d))

  inert : (D : Word → Set) (h : Word) (p : h ≡ h) (v : D h) → subst D p v ≡ v
  inert D h p v = cong (λ q → subst D q v) (discrete h h p refl)

-- Sharpness for arbitrary renaming. At integer h all facts f ≤ h
-- are sealed. Successor is strict at every history. Translation of
-- both histories and facts by one preserves every test and square.
-- No initial history is distinguished and true facts extend without
-- bound to the left. This recoding would fail if an origin were fixed.
module Shift where
  data Integer : Set where
    pos neg : Nat → Integer

  up : Integer → Integer
  up (pos n) = pos (suc n)
  up (neg zero) = pos zero
  up (neg (suc n)) = neg n

  down : Integer → Integer
  down (neg n) = neg (suc n)
  down (pos zero) = neg zero
  down (pos (suc n)) = pos n

  move : Iso Integer Integer
  to move = up
  from move = down
  to-from move (pos zero) = refl
  to-from move (pos (suc _)) = refl
  to-from move (neg _) = refl
  from-to move (pos _) = refl
  from-to move (neg zero) = refl
  from-to move (neg (suc _)) = refl

  known : Integer → Integer → Set
  known (pos m) (pos n) = n ≤ m
  known (pos _) (neg _) = ⊤
  known (neg _) (pos _) = ⊥
  known (neg m) (neg n) = m ≤ n

  seen-later : (h f : Integer) → known h f → known (up h) f
  seen-later (pos _) (pos _) p = Tape.before p
  seen-later (pos _) (neg _) p = tt
  seen-later (neg _) (pos _) ()
  seen-later (neg zero) (neg _) p = tt
  seen-later (neg (suc _)) (neg _) (s≤s p) = Tape.before p

  model : System
  H model = Integer
  Offer model _ = ⊤
  Legal model _ _ = ⊤
  decide model _ _ = inl tt
  I model h _ = up h
  Fact model = Integer
  Holds model = known
  keep model h _ = seen-later h

  strict : Strict model
  strict (pos n) _ = pos (suc n) , ≤-refl , Observation.impossible model
  strict (neg zero) _ = pos zero , z≤n , (λ ())
  strict (neg (suc n)) _ = neg n , ≤-refl , Observation.impossible model

  slide : Recoding model model
  state slide = move
  act slide h = ident
  square slide h a = refl
  facts slide = move
  preserve slide (pos _) (pos _) p = s≤s p
  preserve slide (pos _) (neg zero) _ = z≤n
  preserve slide (pos _) (neg (suc _)) _ = tt
  preserve slide (neg _) (pos _) ()
  preserve slide (neg zero) (neg zero) _ = z≤n
  preserve slide (neg zero) (neg (suc _)) _ = tt
  preserve slide (neg (suc _)) (neg (suc _)) (s≤s p) = p
  reflect slide (pos _) (pos _) (s≤s p) = p
  reflect slide (pos _) (neg _) _ = tt
  reflect slide (neg zero) (pos _) ()
  reflect slide (neg (suc _)) (pos _) ()
  reflect slide (neg zero) (neg _) _ = z≤n
  reflect slide (neg (suc _)) (neg zero) ()
  reflect slide (neg (suc _)) (neg (suc _)) p = s≤s p

  advance : (h : Integer) → Reach.Steps model 1 h (up h)
  advance h = Reach.step (tt , tt) Reach.stop

  recoded-return : (h : Integer) → to (state (inverse slide)) (up h) ≡ h
  recoded-return = from-to move

-- Mere retention and an injective update need not prevent legal cycles.
module Toggle where
  turn : Bool → Bool
  turn false = true
  turn true = false

  twice : (b : Bool) → turn (turn b) ≡ b
  twice false = refl
  twice true = refl

  injective : Injective turn
  injective {x} {y} e = trans (sym (twice x)) (trans (cong turn e) (twice y))

  model : System
  H model = Bool
  Offer model _ = ⊤
  Legal model _ _ = ⊤
  decide model _ _ = inl tt
  I model h _ = turn h
  Fact model = ⊤
  Holds model _ _ = ⊤
  keep model _ _ _ u = u

  cycle : Reach.Steps model 2 false false
  cycle = Reach.step (tt , tt) (Reach.step (tt , tt) Reach.stop)

  weak : ¬ Strict model
  weak strict = Reach.distinct strict cycle refl

-- An exact boundary on what an arbitrary choice of observables buys.
-- If all finite reachability proofs can be used as commitments, banning
-- reversal itself supplies strict persistent observations. No decision
-- procedure for reachability, no publication of those tests, and no
-- separation of histories by an independent experiment follow.
module Ancestry where
  open Reach

  snoc : {h k : H S} → Steps S n h k → (a : A S k) →
         Steps S (suc n) h (I S k a)
  snoc stop a = step a stop
  snoc (step b t) a = step b (snoc t a)

  NoUndo : System → Set
  NoUndo S = (h : H S) (a : A S h) (n : Nat) → ¬ Steps S n (I S h a) h

  necessary : Strict S → NoUndo S
  necessary strict h a n = irreversible strict (step a stop)

  observe : System → System
  H (observe S) = H S
  Offer (observe S) = Offer S
  Legal (observe S) = Legal S
  decide (observe S) = decide S
  I (observe S) = I S
  Fact (observe S) = H S
  Holds (observe S) h f = Σ Nat (λ n → Steps S n f h)
  keep (observe S) h a f (n , t) = suc n , snoc t a

  sufficient : NoUndo S → Strict (observe S)
  sufficient {S} no h a = I S h a , (zero , stop) , λ { (n , t) → no h a n t }

  exact : Strict (observe S) → NoUndo S
  exact strict h a n t with strict h a
  ... | f , p , q = q (extend p t)
    where
    extend : {T : System} {m : Nat} {k l v : H T} →
             Holds (observe T) k v → Steps T m k l → Holds (observe T) l v
    extend u stop = u
    extend (j , path) (step b s) = extend (suc j , snoc path b) s

  recode : Recoding S T → Recoding (observe S) (observe T)
  state (recode r) = state r
  act (recode r) = act r
  square (recode r) = square r
  facts (recode r) = state r
  preserve (recode r) h f (n , t) = n , run r t
  reflect (recode r) h f (n , t) = n , back r t

-- Another sufficient condition for separation modulo recodings.
-- Require the legal past of the source to be well-founded. This is
-- stronger than the existence of some finite construction from an origin.
-- A return via recoding would generate ever earlier copies of one run.
module Past (S : System) where
  open Reach

  data Founded (h : H S) : Set where
    prior : ((k : H S) (n : Nat) → Steps S (suc n) k h → Founded k) → Founded h

  no-return : {h k : H S} → Founded h → Steps S (suc n) h k →
              (r : Recoding S S) → ¬ (to (state r) k ≡ h)
  no-return {n} {h} (prior past) t r e = no-return (past _ n lower) lower r refl
    where
    lower : Steps S (suc n) (to (state r) h) h
    lower = subst (Steps S (suc n) (to (state r) h)) e (run r t)

-- An additional check when *raw* submissions, including refused ones,
-- must be translated. A bijection of offers agreeing with admissible
-- acts determines agreement on the accept/reject answer. The rejected
-- witnesses need not be identified.
module Requests {S T : System} (r : Recoding S T)
    (raw : (h : H S) → Iso (Offer S h) (Offer T (to (state r) h)))
    (agrees : (h : H S) (a : A S h) → fst (to (act r h) a) ≡ to (raw h) (fst a)) where

  yes : (h : H S) (x : Offer S h) → Legal S h x →
        Legal T (to (state r) h) (to (raw h) x)
  yes h x p = subst (Legal T (to (state r) h)) (agrees h (x , p))
                    (snd (to (act r h) (x , p)))

  back : (h : H S) (x : Offer S h) →
         Legal T (to (state r) h) (to (raw h) x) → Legal S h x
  back h x q = subst (Legal S h) eq (snd a)
    where
    b : A T (to (state r) h)
    b = to (raw h) x , q
    a = from (act r h) b
    eq : fst a ≡ x
    eq = iso-to-inj (raw h) (trans (sym (agrees h a)) (cong fst (to-from (act r h) b)))

  accepts : {P : Set} → Dec P → Bool
  accepts (inl _) = true
  accepts (inr _) = false

  same-answer : (h : H S) (x : Offer S h) →
    accepts (decide S h x) ≡ accepts (decide T (to (state r) h) (to (raw h) x))
  same-answer h x with decide S h x | decide T (to (state r) h) (to (raw h) x)
  ... | inl p | inl q = refl
  ... | inr p | inr q = refl
  ... | inl p | inr q = ⊥-elim (q (yes h x p))
  ... | inr p | inl q = ⊥-elim (p (back h x q))

module BitRequests (e : Iso Bool Bool) where
  module Test = Requests (Tape.Rename.rename e) (λ h → e) (λ h a → refl)
  open Test public
