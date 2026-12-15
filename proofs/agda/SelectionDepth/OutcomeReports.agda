{-# OPTIONS --safe --without-K #-}

module SelectionDepth.OutcomeReports where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Agda.Builtin.Unit using (⊤; tt)

-- A report is a subset of outcomes at a completed, marked step. We
-- compare membership by mutual implication, ignoring proof witnesses.
-- Coarsening a report takes its direct image. It does not rerun a policy.
--
-- Proof.representation: D(X,a,x) iff x = a or D(Bool,false,true).
-- exactly-two / decides: the report is canonical iff that test is decidable.
-- actual / possible / distinct: both reports exist and differ.
-- Minimality: an adequate searchable family contains both kinds, and
-- any family containing both recovers the support and the marked label.

data ⊥ : Set where

data Dec (P : Set) : Set where
  yes : P → Dec P
  no  : (P → ⊥) → Dec P

record _↔_ (P Q : Set) : Set where
  constructor iff
  field
    to   : P → Q
    from : Q → P
open _↔_

data _∨_ (P Q : Set) : Set where
  left  : P → P ∨ Q
  right : Q → P ∨ Q

module Logic where
  absurd : {A : Set} → ⊥ → A
  absurd ()

  subst : {A : Set} (P : A → Set) {x y : A} → x ≡ y → P x → P y
  subst P refl p = p

  sym : {A : Set} {x y : A} → x ≡ y → y ≡ x
  sym refl = refl

  cong : {X Y : Set} (f : X → Y) {x y : X} → x ≡ y → f x ≡ f y
  cong f refl = refl
open Logic

Onto : {X Y : Set} → (X → Y) → Set
Onto {X} f = ∀ y → Σ X (λ x → f x ≡ y)

data Three : Set where
  center l r : Three

-- C may restrict the carriers, e.g. to finite sets. We need only the
-- two test carriers and the ability to isolate a point by equality.
module Classification (C : Set → Set) (two : C Bool) (three : C Three)
                      (eq : ∀ {X} → C X → (x y : X) → Dec (x ≡ y)) where

  record Report : Set₁ where
    field
      keep : ∀ {X} → C X → X → X → Set
      nonempty : ∀ {X} (c : C X) a → Σ X (keep c a)
      -- Both inclusions of f[D(X,a)] = D(Y,f(a)).
      push : ∀ {X Y} (c : C X) (d : C Y) (f : X → Y) → Onto f →
             ∀ a x → keep c a x → keep d (f a) (f x)
      lift : ∀ {X Y} (c : C X) (d : C Y) (f : X → Y) → Onto f →
             ∀ a y → keep d (f a) y →
             Σ X (λ x → Σ (keep c a x) (λ _ → f x ≡ y))
  open Report

  Same : Report → Report → Set₁
  Same D E = ∀ {X} (c : C X) a x → keep D c a x ↔ keep E c a x

  -- Any uniform proposition P yields a report. The extreme cases
  -- report just the mark, or every possibility, respectively.
  family : Set → Report
  keep (family P) c a x = (x ≡ a) ∨ P
  nonempty (family P) c a = a , left refl
  push (family P) c d f s a x (left p) = left (cong f p)
  push (family P) c d f s a x (right p) = right p
  lift (family P) c d f s a y (left p) = a , left refl , sym p
  lift (family P) c d f s a y (right p) with s y
  ... | x , e = x , right p , e

  actual possible : Report
  actual = family ⊥
  possible = family ⊤

  distinct : Same possible actual → ⊥
  distinct same with to (same two false true) (right tt)
  ... | left ()
  ... | right ()

  module Tests where
    isolate-l isolate-r : Three → Bool
    isolate-l l = true
    isolate-l _ = false
    isolate-r r = true
    isolate-r _ = false

    onto-l : Onto isolate-l
    onto-l false = center , refl
    onto-l true  = l , refl

    onto-r : Onto isolate-r
    onto-r false = center , refl
    onto-r true  = r , refl

    -- Map x to bit b and everything else to its opposite.
    flip : Bool → Bool
    flip false = true
    flip true  = false

    module Test {X : Set} (c : C X) (x : X) (b : Bool) where
      f : X → Bool
      f z with eq c z x
      ... | yes _ = b
      ... | no  _ = flip b

      hit : f x ≡ b
      hit with eq c x x
      ... | yes _ = refl
      ... | no p = absurd (p refl)

      miss : ∀ y → (y ≡ x → ⊥) → f y ≡ flip b
      miss y ne with eq c y x
      ... | yes p = absurd (ne p)
      ... | no  _ = refl

      unique : ∀ z → f z ≡ b → z ≡ x
      unique z with eq c z x
      ... | yes p = λ _ → p
      ... | no _ = λ p → absurd (different b p)
        where
        different : ∀ v → flip v ≡ v → ⊥
        different false ()
        different true ()

      onto : ∀ y → (y ≡ x → ⊥) → Onto f
      onto y ne v with eq two v b
      ... | yes refl = x , hit
      ... | no p = y , subst (λ t → f y ≡ t) (other v b p) (miss y ne)
        where
        other : ∀ v w → (v ≡ w → ⊥) → flip w ≡ v
        other false false n = absurd (n refl)
        other false true n = refl
        other true false n = refl
        other true true n = absurd (n refl)

  open Tests

  module Proof (D : Report) where
    P : Set
    P = keep D two false true

    -- Every witness in the three-point report lands at the marked
    -- bit under at least one of the two surjections.
    seed : keep D two false false
    seed with nonempty D three center
    ... | center , w = push D three two isolate-l onto-l center center w
    ... | l , w = push D three two isolate-r onto-r center l w
    ... | r , w = push D three two isolate-l onto-l center r w

    -- A singleton fiber lets us read membership back from one bit.
    private
      read : ∀ {X} (c : C X) a x b → Onto (Test.f c x b) →
             Test.f c x b a ≡ false → keep D c a x ↔ keep D two false b
      read c a x b s e = iff forward backward
        where
        open Test c x b
        forward : keep D c a x → keep D two false b
        forward w = subst (λ t → keep D two t b) e
          (subst (keep D two (f a)) hit (push D c two f s a x w))

        backward : keep D two false b → keep D c a x
        backward w with lift D c two f s a b (subst (λ t → keep D two t b) (sym e) w)
        ... | z , p , q = subst (keep D c a) (unique z q) p

    marked : ∀ {X} (c : C X) a → keep D c a a
    marked c a with nonempty D c a
    ... | y , w with eq c y a
    ...   | yes refl = w
    ...   | no ne = from (read c a a false (Test.onto c a false y ne)
                           (Test.hit c a false)) seed

    unmarked : ∀ {X} (c : C X) a x → (a ≡ x → ⊥) → keep D c a x ↔ P
    unmarked c a x ne = read c a x true (Test.onto c x true a ne)
                           (Test.miss c x true a ne)

    -- Constructive normal form, with no decidability of membership.
    representation : Same D (family P)
    representation c a x with eq c a x
    ... | yes refl = iff (λ _ → left refl) (λ _ → marked c a)
    ... | no ne = iff (λ w → right (to (unmarked c a x ne) w)) back
      where
      back : (x ≡ a) ∨ P → keep D c a x
      back (left p) = absurd (ne (sym p))
      back (right p) = from (unmarked c a x ne) p

  -- Deciding this single binary test suffices for the exact count.
  data Canonical (D : Report) : Set₁ where
    only-mark : Same D actual → Canonical D
    all-points : Same D possible → Canonical D

  exclusive : (D : Report) → Same D actual → Same D possible → ⊥
  exclusive D one all = distinct λ c a x →
    iff (λ w → to (one c a x) (from (all c a x) w))
        (λ w → to (all c a x) (from (one c a x) w))

  full-if : (D : Report) → Proof.P D → Same D possible
  full-if D p = λ c a x →
    iff (λ _ → right tt) (λ _ → from (Proof.representation D c a x) (right p))

  singleton-if : (D : Report) → (Proof.P D → ⊥) → Same D actual
  singleton-if D n = λ c a x →
    iff (λ w → reject (to (Proof.representation D c a x) w))
        (λ w → from (Proof.representation D c a x) (include w))
    where
    reject : {Q : Set} → Q ∨ Proof.P D → Q ∨ ⊥
    reject (left q) = left q
    reject (right p) = right (n p)
    include : {Q : Set} → Q ∨ ⊥ → Q ∨ Proof.P D
    include (left q) = left q
    include (right ())

  exactly-two : (D : Report) → Dec (Proof.P D) → Canonical D
  exactly-two D (yes p) = all-points (full-if D p)
  exactly-two D (no n) = only-mark (singleton-if D n)

  decides : (D : Report) → Canonical D → Dec (Proof.P D)
  decides D (all-points all) = yes (from (all two false true) (right tt))
  decides D (only-mark one) = no λ w → impossible (to (one two false true) w)
    where
    impossible : (true ≡ false) ∨ ⊥ → ⊥
    impossible (left ())
    impossible (right ())

  -- The possible carrier is private. The reader sees only subsets of
  -- the common label set L. Even the carrier size may vary between runs.
  module Minimality where
    record Run (L : Set) : Set₁ where
      constructor run
      field
        X : Set
        c : C X
        a : X
        label : X → L
        injective : ∀ x y → label x ≡ label y → x ≡ y

      mark : L
      mark = label a

      output : Report → L → Set
      output D z = Σ X (λ x → Σ (keep D c a x) (λ _ → label x ≡ z))
    open Run

    Agree : ∀ {L} → Run L → Run L → Report → Set
    Agree S T D = ∀ z → output S D z ↔ output T D z

    private
      change : ∀ {L} (S T : Run L) {D E} → Same D E → Agree S T D → Agree S T E
      change S T {D} {E} same agree z = iff (via S T (to (agree z))) (via T S (from (agree z)))
        where
        via : ∀ U V → (output U D z → output V D z) → output U E z → output V E z
        via U V move (x , w , h) with move (x , from (same (c U) (a U) x) w , h)
        ... | y , v , k = y , to (same (c V) (a V) y) v , k

      reverse : ∀ {D E} → Same D E → Same E D
      reverse same c a x = iff (from (same c a x)) (to (same c a x))

      read-mark : ∀ {L} (S : Run L) z → output S actual z → mark S ≡ z
      read-mark S z (_ , left refl , h) = h
      read-mark S z (_ , right () , _)

    module Family {I : Set} (R : I → Report) where
      Adequate : Set₁
      Adequate = ∀ {L} (S T : Run L) → (∀ i → Agree S T (R i)) →
                 Σ (mark S ≡ mark T) (λ _ → Agree S T possible)

      record Both : Set₁ where
        constructor both
        field
          i j : I
          singleton : Same (R i) actual
          full : Same (R j) possible

      different : (b : Both) → Both.i b ≡ Both.j b → ⊥
      different (both i j one all) refl = exclusive (R i) one all

      suffice : Both → Adequate
      suffice (both i j one all) S T agree =
        read-mark S (mark T) (from (change S T {R i} {actual} one (agree i) (mark T))
          (a T , left refl , refl)) , change S T {R j} {possible} all (agree j)

      -- The finite searches below use only one binary test per report.
      module Necessity (unit : C ⊤) (ok : Adequate) where
        private
          pair : Bool → Run Bool
          pair b = run Bool two b (λ x → x) (λ x y h → h)

          single : Run Bool
          single = run ⊤ unit tt (λ _ → false) (λ { tt tt _ → refl })

          -- Same support, opposite marks.
          need-singleton : (∀ i → Proof.P (R i)) → ⊥
          need-singleton all with ok (pair false) (pair true) (λ i →
            change (pair false) (pair true) {possible} {R i}
              (reverse {R i} {possible} (full-if (R i) (all i))) common)
            where
            common : Agree (pair false) (pair true) possible
            common z = iff (λ _ → z , right tt , refl) (λ _ → z , right tt , refl)
          ... | () , _

          -- Same mark, different supports.
          need-full : (∀ i → Proof.P (R i) → ⊥) → ⊥
          need-full none with ok single (pair false) (λ i →
            change single (pair false) {actual} {R i}
              (reverse {R i} {actual} (singleton-if (R i) (none i))) common)
            where
            common : Agree single (pair false) actual
            common z = iff (λ w → false , left refl , read-mark single z w)
                           (λ w → tt , left refl , read-mark (pair false) z w)
          ... | _ , same with from (same true) (true , right tt , refl)
          ...   | _ , _ , ()

        -- Searchable indices include every explicitly enumerated finite
        -- family. The search operation is independent of the reports.
        necessary : ((P : I → Set) → (∀ i → Dec (P i)) → Dec (Σ I P)) →
                    (∀ i → Dec (Proof.P (R i))) → Both
        necessary search d with search (λ i → Proof.P (R i) → ⊥) (λ i → neg (d i))
                              | search (λ i → Proof.P (R i)) d
          where
          neg : {P : Set} → Dec P → Dec (P → ⊥)
          neg (yes p) = no (λ n → n p)
          neg (no n) = yes n
        ... | yes (i , n) | yes (j , p) =
          both i j (singleton-if (R i) n) (full-if (R j) p)
        ... | _ | no n with need-full (λ i p → n (i , p))
        ...   | ()
        necessary search d | no n | yes _ with need-singleton every
          where
          every : ∀ i → Proof.P (R i)
          every i with d i
          ... | yes p = p
          ... | no q = absurd (n (i , q))
        ...   | ()

    pair-of-reports : Bool → Report
    pair-of-reports false = actual
    pair-of-reports true  = possible

    pair-adequate : Family.Adequate pair-of-reports
    pair-adequate = Family.suffice pair-of-reports (Family.both false true
      (λ c a x → iff (λ w → w) (λ w → w)) (λ c a x → iff (λ w → w) (λ w → w)))
