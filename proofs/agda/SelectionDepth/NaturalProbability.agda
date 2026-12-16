{-# OPTIONS --safe --without-K #-}

-- Paper 2. Does a bare finite outcome space determine weights?
-- First allow every surjection. Then keep the source of each label,
-- so a coarse observation still knows which fine events it represents.
module SelectionDepth.NaturalProbability where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import SelectionDepth.RegisterTests
  using (Finite; Test; empty; full; _∪_; _∨_; Member; here; there)
open Finite

data ⊥ : Set where

private
  sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
  sym refl = refl

  infixr 2 _∙_
  _∙_ : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
  refl ∙ p = p

  cong : ∀ {A B : Set} (f : A → B) {x y} → x ≡ y → f x ≡ f y
  cong f refl = refl

  neg : Bool → Bool
  neg false = true
  neg true = false

  id : ∀ {A : Set} → A → A
  id x = x

  data Search {X : Set} (U : Test X) (xs : List X) : Set where
    hit : ∀ x → U x ≡ true → Search U xs
    miss : (∀ x → Member x xs → U x ≡ false) → Search U xs

  find : ∀ {X} (U : Test X) xs → Search U xs
  find U [] = miss (λ x ())
  find U (x ∷ xs) with U x in p
  ... | true = hit x p
  ... | false with find U xs
  ...   | hit y q = hit y q
  ...   | miss m = miss λ where
    .x here → p
    y (there i) → m y i

  two : Finite Bool
  values two = false ∷ true ∷ []
  covers two false = here
  covers two true = there here
  atom two false = neg
  atom two true = id
  self two false = refl
  self two true = refl
  exact two false false p = refl
  exact two true true p = refl

  data Three : Set where
    a b c : Three

  three : Finite Three
  values three = a ∷ b ∷ c ∷ []
  covers three a = here
  covers three b = there here
  covers three c = there (there here)
  atom three a a = true
  atom three b b = true
  atom three c c = true
  atom three _ _ = false
  self three a = refl
  self three b = refl
  self three c = refl
  exact three a a p = refl
  exact three b b p = refl
  exact three c c p = refl

Onto : {X Y : Set} → (X → Y) → Set
Onto {X} f = ∀ y → Σ X (λ x → f x ≡ y)

Disjoint : ∀ {X} → Test X → Test X → Set
Disjoint U V = ∀ x → U x ≡ true → V x ≡ false

-- Only the following fragment of the additive laws is needed.
-- T is total mass, e.g. 1 for probabilities or N for N equally
-- weighted micro-outcomes before division by N.
record Scale : Set₁ where
  field
    M : Set
    O T : M
    _+_ : M → M → M
    unit-l : ∀ x → O + x ≡ x
    unit-r : ∀ x → x + O ≡ x
    cancel : ∀ x y z → x + y ≡ x + z → y ≡ z
    distinct : O ≡ T → ⊥

module Weights (S : Scale) where
  open Scale S

  record Law (X : Set) : Set where
    field
      μ : Test X → M
      ext : ∀ U V → (∀ x → U x ≡ V x) → μ U ≡ μ V
      zero : μ empty ≡ O
      total : μ full ≡ T
      add : ∀ U V → Disjoint U V → μ (U ∪ V) ≡ μ U + μ V
  open Law

  record Natural : Set₁ where
    field
      law : ∀ {X} → Finite X → X → Law X
      push : ∀ {X Y} (F : Finite X) (G : Finite Y) (f : X → Y) →
             Onto f → ∀ x V → μ (law F x) (λ y → V (f y)) ≡ μ (law G (f x)) V
  open Natural

  point : Bool → M
  point false = O
  point true = T

  private
    point-add : ∀ i j → (i ≡ true → j ≡ false) →
                point (i ∨ j) ≡ point i + point j
    point-add false j _ = sym (unit-l (point j))
    point-add true j e rewrite e refl = sym (unit-r T)

  dirac : Natural
  μ (law dirac F x) U = point (U x)
  ext (law dirac F x) U V e = cong point (e x)
  zero (law dirac F x) = refl
  total (law dirac F x) = refl
  add (law dirac F x) U V d = point-add (U x) (V x) (d x)
  push dirac F G f onto x V = refl

  module Uniqueness (A : Natural) where
    -- The three events {b}, {c}, {b,c} all have the same
    -- characteristic target, with the mark on false.
    private
      L = law A three a
      B = atom three b
      C = atom three c
      p = μ (law A two false) id

      pb : μ L B ≡ p
      pb = push A three two B (λ where false → a , refl ; true → b , refl) a id
      pc : μ L C ≡ p
      pc = push A three two C (λ where false → a , refl ; true → c , refl) a id
      pbc : μ L (B ∪ C) ≡ p
      pbc = push A three two (B ∪ C) (λ where false → a , refl ; true → b , refl) a id

    off-bit : p ≡ O
    off-bit = cancel p p O
      (cong (λ t → t + p) (sym pb) ∙ cong (μ L B +_) (sym pc) ∙
       sym (add L B C (λ where b _ → refl)) ∙ pbc ∙ sym (unit-r p))

    -- If U misses the mark, it is either empty or itself onto Bool.
    off : ∀ {X} (F : Finite X) x U → U x ≡ false → μ (law A F x) U ≡ O
    off F x U e with find U (values F)
    ... | miss m = ext (law A F x) U empty (λ y → m y (covers F y)) ∙ zero (law A F x)
    ... | hit y h =
      push A F two U (λ where false → x , e ; true → y , h) x id ∙
      cong (λ u → μ (law A two u) id) e ∙ off-bit

    on : ∀ {X} (F : Finite X) x U → U x ≡ true → μ (law A F x) U ≡ T
    on F x U e = sym (unit-r (μ K U)) ∙ cong (μ K U +_) (sym (off F x V (cong neg e))) ∙
                 sym (add K U V (λ y → cong neg)) ∙ ext K (U ∪ V) full all ∙ total K
      where
      K = law A F x
      V = λ y → neg (U y)
      all : ∀ y → (U ∪ V) y ≡ true
      all y with U y
      ... | true = refl
      ... | false = refl

    only-dirac : ∀ {X} (F : Finite X) x U → μ (law A F x) U ≡ μ (law dirac F x) U
    only-dirac F x U with U x in e
    ... | false = off F x U e
    ... | true = on F x U e

    -- Any unpointed rule on nonempty carriers would induce such a
    -- pointed rule by ignoring the supplied point.
    no-unmarked : (∀ {X} (F : Finite X) x y U → μ (law A F x) U ≡ μ (law A F y) U) → ⊥
    no-unmarked independent = distinct
      (sym off-bit ∙ independent two false true id ∙ only-dirac two true id)

  -- A fixed source gives additional structure. A reading of Z is a
  -- quotient f : Z ↠ X. Two readings can have the same label set but
  -- induce different weights on it.
  pushforward : ∀ {Z X} → Law Z → (Z → X) → Law X
  μ (pushforward P f) V = μ P (λ z → V (f z))
  ext (pushforward P f) U V e = ext P _ _ (λ z → e (f z))
  zero (pushforward P f) = zero P
  total (pushforward P f) = total P
  add (pushforward P f) U V d = add P (λ z → U (f z)) (λ z → V (f z)) (λ z → d (f z))

  module Source (Z : Set) where
    record Compatible : Set₁ where
      field
        assign : ∀ {X} (f : Z → X) → Onto f → Law X
        merge : ∀ {X Y} (f : Z → X) (g : Z → Y) (h : X → Y) →
                (s : Onto f) (t : Onto g) → Onto h → (∀ z → h (f z) ≡ g z) →
                ∀ V → μ (assign f s) (λ x → V (h x)) ≡ μ (assign g t) V
    open Compatible

    extend : Law Z → Compatible
    assign (extend P) f _ = pushforward P f
    merge (extend P) f g h s t u eq V = ext P _ _ (λ z → cong V (eq z))

    restrict : Compatible → Law Z
    restrict K = assign K id (λ z → z , refl)

    recover : ∀ P U → μ (restrict (extend P)) U ≡ μ P U
    recover P U = refl

    unique : ∀ K {X} (f : Z → X) (s : Onto f) V →
             μ (assign (extend (restrict K)) f s) V ≡ μ (assign K f s) V
    unique K f s V = merge K id f f (λ z → z , refl) s s (λ _ → refl) V

-- Positive example in exact integer units. An event of count m in
-- the three-ticket register has normalized probability m / 3.
module Tickets where
  open import Agda.Builtin.Nat using (Nat; suc; _+_)

  private
    unit : ∀ n → n + 0 ≡ n
    unit 0 = refl
    unit (suc n) = cong suc (unit n)

    step : ∀ n m → n + suc m ≡ suc (n + m)
    step 0 m = refl
    step (suc n) m = cong suc (step n m)

    cancel : ∀ n i j → n + i ≡ n + j → i ≡ j
    cancel 0 i j p = p
    cancel (suc n) i j p = cancel n i j (strip p)
      where
      strip : ∀ {u v} → suc u ≡ suc v → u ≡ v
      strip refl = refl

    scale : Scale
    scale = record { M = Nat ; O = 0 ; T = 3 ; _+_ = _+_
                   ; unit-l = λ _ → refl ; unit-r = unit
                   ; cancel = cancel ; distinct = λ () }

    bit : Bool → Nat
    bit false = 0
    bit true = 1

    count : ∀ {X} → List X → Test X → Nat
    count [] U = 0
    count (x ∷ xs) U = bit (U x) + count xs U

    split : ∀ i j m n → (i ≡ true → j ≡ false) →
            bit (i ∨ j) + (m + n) ≡ (bit i + m) + (bit j + n)
    split false false m n d = refl
    split false true m n d = sym (step m n)
    split true j m n d rewrite d refl = refl

    union : ∀ {X} (xs : List X) U V → Disjoint U V →
            count xs (U ∪ V) ≡ count xs U + count xs V
    union [] U V d = refl
    union (x ∷ xs) U V d =
      cong (bit ((U ∪ V) x) +_) (union xs U V d) ∙
      split (U x) (V x) (count xs U) (count xs V) (d x)

  open Weights scale
  open Law
  open Source Three
  open Compatible

  private
    tickets : Law Three
    μ tickets = count (values three)
    ext tickets U V e rewrite e a | e b | e c = refl
    zero tickets = refl
    total tickets = refl
    add tickets = union (values three)

    one two-of-three : Three → Bool
    one = atom three b
    two-of-three = atom three b ∪ atom three c

  singleton-bin : μ (assign (extend tickets) one
                      (λ where false → a , refl ; true → b , refl)) id ≡ 1
  singleton-bin = refl

  merged-bin : μ (assign (extend tickets) two-of-three
                   (λ where false → a , refl ; true → b , refl)) id ≡ 2
  merged-bin = refl
