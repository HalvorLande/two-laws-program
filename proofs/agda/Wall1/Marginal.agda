{-# OPTIONS --safe --without-K #-}

module Wall1.Marginal where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat; zero; suc; _*_)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.SelfContainmentGenerativity
  using (⊥; ⊥-elim; ¬_; ⊤; tt; _×_; _,_; _⊎_; inl; inr; cong;
         _≤_; z≤n; s≤s; ≤-refl; ≤-trans; _<_; Fin; fzero; fsuc; fsuc-inj; fin-inj-le;
         inhabited-fin-positive; CertifiedPhaseJG; MarginalCount)
open import LawV2.ResponseCompleteness using (≤-add-mono)

-- Q is a common external space of public tests, including the level,
-- boundary and computation contract of each question. A profile records
-- evidence of execution. All tests are fixed before comparing candidates.
-- Test formation inside a particular basis may be part of execution.
Gain : {Q : Set} → (Q → Set) → (Q → Set) → Q → Set
Gain old new q = new q × (¬ old q)

Productive : {Q : Set} → (Q → Set) → (Q → Set) → Set
Productive {Q} old new = Σ Q (Gain old new)

infix 4 _⊑_
_⊑_ : {Q : Set} → (Q → Set) → (Q → Set) → Set
A ⊑ B = ∀ q → A q → B q

module _ {Q : Set} {A B C : Q → Set} where
  chain : A ⊑ B → B ⊑ C → A ⊑ C
  chain f g q p = g q (f q p)

module _ {Q : Set} {A B : Q → Set} where
  -- Any replay back into the old basis rules out a witnessed gain.
  rollback : B ⊑ A → ¬ Productive A B
  rollback replay (q , (w , no)) = no (replay q w)

module _ {Q : Set} {A B C : Q → Set} where
  fresh : A ⊑ B → Gain C A ⊑ Gain C B
  fresh lift q (w , no) = lift q w , no

  -- Total comparison and comparison of the marginals coincide when
  -- membership in the old basis is decidable and that basis is retained.
  -- We never infer old non-derivability from a failed search.
  recover-inclusion : (∀ q → C q ⊎ (¬ C q)) → C ⊑ B →
                      Gain C A ⊑ Gain C B → A ⊑ B
  recover-inclusion dec wk inc q a with dec q
  ... | inl c = wk q c
  ... | inr n = _×_.proj₁ (inc q (a , n))

-- A Pareto preorder for one fixed history. X, Y are profiles of
-- newly executable observations. Costs must refer to the same burden
-- scale. A dominating candidate must preserve every marginal capability.
Covers Dominates : {Q : Set} → (Q → Set) → (Q → Set) → Nat → Nat → Set
Covers X Y i j = (Y ⊑ X) × (i ≤ j)
Dominates X Y i j = Covers X Y i j × (¬ Covers Y X j i)

-- All proper self-standing continuations count, including those reached
-- by deleting more than a single component. Suff should include admissibility.
Prime : {C : Set} → (C → C → Set) → (C → Set) → C → Set
Prime Part Suff x = ∀ y → Part y x → ¬ Suff y

module _ {Q : Set} {X Y Z : Q → Set} {i j k : Nat} where
  covers-trans : Covers X Y i j → Covers Y Z j k → Covers X Z i k
  covers-trans (xy , ij) (yz , jk) = chain yz xy , ≤-trans ij jk

module _ {Q : Set} {X Y Z : Q → Set} {i j k : Nat} where
  dominates-trans : Dominates X Y i j → Dominates Y Z j k → Dominates X Z i k
  dominates-trans (xy , no) (yz , _) =
    covers-trans xy yz , (λ zx → no (covers-trans yz zx))

module _ {Q : Set} {X Y : Q → Set} {i j : Nat} where
  strict-gain : Covers X Y i j → Productive Y X → Dominates X Y i j
  strict-gain xy new = xy , (λ yx → rollback (_×_.proj₁ yx) new)

  strict-burden : Covers X Y i j → i < j → Dominates X Y i j
  strict-burden xy lt = xy , (λ yx → absurd (≤-trans lt (_×_.proj₂ yx)))
    where
      absurd : ∀ {n} → ¬ (suc n ≤ n)
      absurd (s≤s h) = absurd h

covers-refl : {Q : Set} (X : Q → Set) (i : Nat) → Covers X X i i
covers-refl _ _ = (λ _ x → x) , ≤-refl

never-self : {Q : Set} (X : Q → Set) (i : Nat) → ¬ Dominates X X i i
never-self _ _ (xx , no) = no xx

-- Finite constructive comparison. A list alone is insufficient. Coverage
-- and a sound decision for every element are explicit arguments.
data Member {C : Set} (x : C) : List C → Set where
  here : ∀ {xs} → Member x (x ∷ xs)
  there : ∀ {y xs} → Member x xs → Member x (y ∷ xs)

Dec : Set → Set
Dec P = P ⊎ (¬ P)

module _ {C : Set} (Part : C → C → Set) (Suff : C → Set)
         (irrefl : ∀ x → ¬ Part x x)
         (desc : ∀ x y z → Part x y → Part y z → Part x z)
         (part? : ∀ x y → Dec (Part x y))
         (suff? : ∀ x → Dec (Suff x)) where
  private
    -- Only the yet relevant competitors have to remain on the list.
    -- Once a smaller sufficient continuation is found, transitivity
    -- prevents any previously passed-over competitor from reappearing.
    seek : (xs : List C) (x : C) → Suff x →
           (∀ z → Suff z → Part z x → Member z xs) →
           Σ C (λ w → Suff w × Prime Part Suff w)
    seek [] x sx cover = x , (sx , λ z p sz → absent (cover z sz p))
      where
      absent : ∀ {z : C} → Member z [] → ⊥
      absent ()
    seek (y ∷ ys) x sx cover with part? y x | suff? y
    ... | inl yx | inl sy = seek ys y sy λ z sz zy →
      tail z zy (cover z sz (desc z y x zy yx))
      where
      tail : ∀ z → Part z y → Member z (y ∷ ys) → Member z ys
      tail .y yy here = ⊥-elim (irrefl y yy)
      tail z zy (there p) = p
    ... | inl yx | inr ny = seek ys x sx λ z sz zx → tail z sz (cover z sz zx)
      where
      tail : ∀ z → Suff z → Member z (y ∷ ys) → Member z ys
      tail .y sy here = ⊥-elim (ny sy)
      tail z sz (there p) = p
    ... | inr nyx | _ = seek ys x sx λ z sz zx → tail z zx (cover z sz zx)
      where
      tail : ∀ z → Part z x → Member z (y ∷ ys) → Member z ys
      tail .y yx here = ⊥-elim (nyx yx)
      tail z zx (there p) = p

  minimal : (xs : List C) → (∀ x → Member x xs) → Σ C Suff →
            Σ C (λ x → Suff x × Prime Part Suff x)
  minimal xs cover (x , sx) = seek xs x sx (λ z _ _ → cover z)

-- Search for a positive counterexample. A full negative certificate
-- requires the entire cover. Repetitions and order affect the witness
-- chosen by this helper, never the asserted existence or absence.
exists? : {C : Set} (P : C → Set) → (∀ z → Dec (P z)) →
          (xs : List C) → (∀ x → Member x xs) → Dec (Σ C P)
exists? {C} P dec xs cover with scan xs
  where
  scan : (ys : List C) → Σ C P ⊎ (∀ z → Member z ys → ¬ P z)
  scan [] = inr (λ z ())
  scan (y ∷ ys) with dec y
  ... | inl p = inl (y , p)
  ... | inr n with scan ys
  ...   | inl w = inl w
  ...   | inr tail = inr (λ { .y here → n ; z (there m) → tail z m })
... | inl w = inl w
... | inr n = inr (λ { (z , p) → n z (cover z) p })

private
  pair? : {A B : Set} → Dec A → Dec B → Dec (A × B)
  pair? (inl a) (inl b) = inl (a , b)
  pair? (inl _) (inr n) = inr (λ { (_ , b) → n b })
  pair? (inr n) _ = inr (λ { (a , _) → n a })

  negate? : {A : Set} → Dec A → Dec (¬ A)
  negate? (inl a) = inr (λ n → n a)
  negate? (inr n) = inl n

prime? : {C : Set} (Part : C → C → Set) (Suff : C → Set) →
         (∀ x y → Dec (Part x y)) → (∀ x → Dec (Suff x)) →
         (xs : List C) → (∀ x → Member x xs) → (x : C) → Dec (Prime Part Suff x)
prime? Part Suff part? suff? xs cover x with
  exists? (λ z → Part z x × Suff z) (λ z → pair? (part? z x) (suff? z)) xs cover
... | inl (z , (p , s)) = inr (λ prime → prime z p s)
... | inr none = inl (λ z p s → none (z , (p , s)))

module Finite {Q : Set} (qs : List Q) (all : ∀ q → Member q qs) where
  inclusion : (X Y : Q → Set) → (∀ q → Dec (X q)) → (∀ q → Dec (Y q)) →
              (X ⊑ Y) ⊎ Productive Y X
  inclusion X Y dx dy with
    exists? (Gain Y X) (λ q → pair? (dx q) (negate? (dy q))) qs all
  ... | inl w = inr w
  ... | inr none = inl lift
    where
    lift : X ⊑ Y
    lift q x with dy q
    ... | inl y = y
    ... | inr n = ⊥-elim (none (q , (x , n)))

  private
    ≤? : (i j : Nat) → Dec (i ≤ j)
    ≤? zero _ = inl z≤n
    ≤? (suc _) zero = inr (λ ())
    ≤? (suc i) (suc j) with ≤? i j
    ... | inl le = inl (s≤s le)
    ... | inr no = inr (λ { (s≤s le) → no le })

    covers? : (X Y : Q → Set) (i j : Nat) →
              (∀ q → Dec (X q)) → (∀ q → Dec (Y q)) → Dec (Covers X Y i j)
    covers? X Y i j dx dy with inclusion Y X dy dx
    ... | inl inc = pair? (inl inc) (≤? i j)
    ... | inr w = inr (λ { (inc , _) → rollback inc w })

  dominates? : (X Y : Q → Set) (i j : Nat) →
               (∀ q → Dec (X q)) → (∀ q → Dec (Y q)) → Dec (Dominates X Y i j)
  dominates? X Y i j dx dy =
    pair? (covers? X Y i j dx dy) (negate? (covers? Y X j i dy dx))

-- Equivalence of availability can relate many spellings to one test.
-- Every test on each side must be accounted for. No cardinality of
-- presentations is used, and no uniqueness of replay proofs is needed.
record Recoding (Q R : Set) : Set₁ where
  field
    Match : Q → R → Set
    forward : ∀ q → Σ R (Match q)
    backward : ∀ r → Σ Q (λ q → Match q r)

  Same : (Q → Set) → (R → Set) → Set
  Same X X′ = ∀ q r → Match q r → (X q → X′ r) × (X′ r → X q)

  same-gain : {A B : Q → Set} {A′ B′ : R → Set} →
              Same A A′ → Same B B′ → Same (Gain A B) (Gain A′ B′)
  same-gain a b q r e with a q r e | b q r e
  ... | (f , g) | (h , k) =
    (λ { (w , n) → h w , (λ p → n (g p)) }) ,
    (λ { (w , n) → k w , (λ p → n (f p)) })

  -- Apply this to same-gain to preserve Productive.
  existence : {X : Q → Set} {X′ : R → Set} → Same X X′ →
              (Σ Q X → Σ R X′) × (Σ R X′ → Σ Q X)
  existence {X} {X′} s = to , from
    where
    to : Σ Q X → Σ R X′
    to (q , w) with forward q
    ... | r , e = r , _×_.proj₁ (s q r e) w
    from : Σ R X′ → Σ Q X
    from (r , w) with backward r
    ... | q , e = q , _×_.proj₂ (s q r e) w

  same-cover : {X Y : Q → Set} {X′ Y′ : R → Set} {i j : Nat} →
               Same X X′ → Same Y Y′ →
               (Covers X Y i j → Covers X′ Y′ i j) ×
               (Covers X′ Y′ i j → Covers X Y i j)
  same-cover {X} {Y} {X′} {Y′} sx sy =
    (λ { (inc , le) → to inc , le }) , (λ { (inc , le) → from inc , le })
    where
    to : Y ⊑ X → Y′ ⊑ X′
    to inc r y with backward r
    ... | q , e = _×_.proj₁ (sx q r e) (inc q (_×_.proj₂ (sy q r e) y))
    from : Y′ ⊑ X′ → Y ⊑ X
    from inc q y with forward q
    ... | r , e = _×_.proj₂ (sx q r e) (inc r (_×_.proj₁ (sy q r e) y))

  same-dominance : {X Y : Q → Set} {X′ Y′ : R → Set} {i j : Nat} →
                   Same X X′ → Same Y Y′ →
                   (Dominates X Y i j → Dominates X′ Y′ i j) ×
                   (Dominates X′ Y′ i j → Dominates X Y i j)
  same-dominance {i = i} {j} sx sy with
    same-cover {i = i} {j} sx sy | same-cover {i = j} {i} sy sx
  ... | (f , g) | (h , k) =
    (λ { (p , n) → f p , (λ q → n (k q)) }) ,
    (λ { (p , n) → g p , (λ q → n (h q)) })

  -- This time use Recoding on continuations. The component relation,
  -- including which sub-bundles stand alone, must also be preserved.
  same-prime : {P : Q → Q → Set} {P′ : R → R → Set}
               {S : Q → Set} {S′ : R → Set} →
               (∀ q r → Match q r → Same (λ x → P x q) (λ y → P′ y r)) →
               Same S S′ → Same (Prime P S) (Prime P′ S′)
  same-prime {P} {P′} {S} {S′} part s q r e = to , from
    where
    to : Prime P S q → Prime P′ S′ r
    to minimal y p w with backward y
    ... | x , m = minimal x (_×_.proj₂ (part q r e x y m) p) (_×_.proj₂ (s x y m) w)
    from : Prime P′ S′ r → Prime P S q
    from minimal x p w with forward x
    ... | y , m = minimal y (_×_.proj₁ (part q r e x y m) p) (_×_.proj₁ (s x y m) w)

-- The precise bridge to the established count. If the tests range over
-- all and only the successor's certified classes, execution in the old
-- basis means membership in the weakening image. For a genuinely public
-- implementation these are obligations to prove, not facts extracted here.
module Audit (J : CertifiedPhaseJG) where
  open CertifiedPhaseJG J

  InImage : GCapAfter → Set
  InImage c = Σ GCapBefore (λ b → wk b ≡ c)

  -- Canonical observation at a key is the key's presence. Its positive
  -- gain is exactly positivity of the certified marginal count.
  Added : Set
  Added = Productive InImage (λ _ → ⊤)

  positive : Added → 1 ≤ gamma
  positive (c , (_ , n)) =
    inhabited-fin-positive (MarginalCount.to-fin countMarg c (λ b e → n (b , e)))

  witness : 1 ≤ gamma → Added
  witness le =
    let i = index le
    in MarginalCount.from-fin countMarg i ,
       (tt , λ { (b , e) → MarginalCount.from-not-in countMarg i b e })
    where
    index : ∀ {n} → 1 ≤ n → Fin n
    index (s≤s _) = fzero

  -- A public test may have aliases. A sound and complete relation to
  -- these audited observations suffices, even without a bijection.
  module _ {Q : Set} (e : Recoding Q GCapAfter)
           {old new : Q → Set}
           (initial : Recoding.Same e old InImage)
           (final : Recoding.Same e new (λ _ → ⊤)) where
    exact : (Productive old new → 1 ≤ gamma) × (1 ≤ gamma → Productive old new)
    exact with Recoding.existence e (Recoding.same-gain e initial final)
    ... | (f , g) = (λ w → positive (f w)) , (λ le → g (witness le))

-- One way to instantiate a profile. A uniform answer can itself be a
-- dependent map on all inputs. Its behavior and proof of admissibility
-- in the basis must refer to that very answer.
record TestSuite : Set₁ where
  field
    Test : Set
    Answer : Test → Set
    Equations : (q : Test) → Answer q → Set

  Basis : Set₁
  Basis = (q : Test) (a : Answer q) → Equations q a → Set

  Executes : Basis → Test → Set
  Executes H q = Σ (Answer q) (λ a → Σ (Equations q a) (H q a))

  -- Retraction preserving the linked answers, their equations and public
  -- replays. Even mere translation of complete answers suffices (rollback).
  eliminates : {H K : Basis} →
               (∀ q a law → K q a law → H q a law) →
               ¬ Productive (Executes H) (Executes K)
  eliminates {H} {K} f =
    rollback {A = Executes H} {Executes K}
      (λ { q (a , (law , r)) → a , (law , f q a law r) })

-- One possible calibration of Critical is a burden-indexed lower bound
-- on pairwise distinguishable executable gains. Apart is an externally
-- justified operational distinction on contracts. Raw names are unsafe
-- whenever the allowed recodings may merge multiple names.
Packing : {Q : Set} → (Q → Q → Set) → (Q → Set) → Nat → Set
Packing {Q} Apart X n =
  Σ (Fin n → Q) (λ test →
    ((i : Fin n) → X (test i)) ×
    (∀ i j → ¬ (i ≡ j) → Apart (test i) (test j)))

-- The operational calibration uses d > 0 and a separate Productive
-- check. Cross multiplication and the following proofs are total even
-- at zero. In particular a zero-cost alias can never pass Productive.
Scaled : {Q : Set} → (Q → Q → Set) → Nat → (Q → Set) → Nat → Set
Scaled D d X cost = Σ Nat (λ n → (cost ≤ d * n) × Packing D X n)

module Threshold {Q R : Set} (e : Recoding Q R)
                 (D : Q → Q → Set) (D′ : R → R → Set) where
  open Recoding e

  Compatible : Set
  Compatible = ∀ q s r u → Match q r → Match s u →
               (D q s → D′ r u) × (D′ r u → D q s)

  stable : {X : Q → Set} {X′ : R → Set} (i : Nat) →
           Compatible → Same X X′ →
           (Packing D X i → Packing D′ X′ i) ×
           (Packing D′ X′ i → Packing D X i)
  stable {X} {X′} i compat sx = to , from
    where
    to : Packing D X i → Packing D′ X′ i
    to (q , (p , sep)) =
      (λ j → fst (forward (q j))) ,
      ((λ j → _×_.proj₁ (sx _ _ (snd (forward (q j)))) (p j)) ,
       λ j k ne → _×_.proj₁ (compat _ _ _ _
         (snd (forward (q j))) (snd (forward (q k)))) (sep j k ne))

    from : Packing D′ X′ i → Packing D X i
    from (r , (p , sep)) =
      (λ j → fst (backward (r j))) ,
      ((λ j → _×_.proj₂ (sx _ _ (snd (backward (r j)))) (p j)) ,
       λ j k ne → _×_.proj₂ (compat _ _ _ _
         (snd (backward (r j))) (snd (backward (r k)))) (sep j k ne))

  invariant : {X : Q → Set} {X′ : R → Set} (d i : Nat) → Compatible → Same X X′ →
              (Scaled D d X i → Scaled D′ d X′ i) × (Scaled D′ d X′ i → Scaled D d X i)
  invariant d i eq s =
    (λ { (n , (p , w)) → n , (p , _×_.proj₁ (stable n eq s) w) }) ,
    (λ { (n , (p , w)) → n , (p , _×_.proj₂ (stable n eq s) w) })

-- A finite count certificate has representatives and an upper bound
-- obtained by classifying every gain without merging apart observations.
-- This avoids any assumption of proof irrelevance for execution evidence.
record Count {Q : Set} (D : Q → Q → Set) (X : Q → Set) (g : Nat) : Set where
  field
    representatives : Packing D X g
    number : (q : Q) → X q → Fin g
    separates : ∀ q r p w → D q r → ¬ (number q p ≡ number r w)

  private
    equal? : ∀ {n} (i j : Fin n) → Dec (i ≡ j)
    equal? fzero fzero = inl refl
    equal? fzero (fsuc _) = inr (λ ())
    equal? (fsuc _) fzero = inr (λ ())
    equal? (fsuc i) (fsuc j) with equal? i j
    ... | inl h = inl (cong fsuc h)
    ... | inr n = inr (λ h → n (fsuc-inj h))

    multiply : (d : Nat) {m n : Nat} → m ≤ n → d * m ≤ d * n
    multiply zero _ = z≤n
    multiply (suc d) le = ≤-add-mono le (multiply d le)

  largest : {n : Nat} → Packing D X n → n ≤ g
  largest {n} (test , (w , dist)) = fin-inj-le key injective
    where
    key : Fin n → Fin g
    key i = number (test i) (w i)
    injective : ∀ {i j} → key i ≡ key j → i ≡ j
    injective {i} {j} e with equal? i j
    ... | inl p = p
    ... | inr ne = ⊥-elim (separates _ _ _ _ (dist i j ne) e)

  exact : (d i : Nat) → (Scaled D d X i → i ≤ d * g) × (i ≤ d * g → Scaled D d X i)
  exact d i = (λ { (n , (p , w)) → ≤-trans p (multiply d (largest w)) }) ,
              (λ p → g , (p , representatives))

-- Typed example of genuinely joint gain. The only observed contract is a
-- circuit at the public port complementing every bit. The intermediate
-- port is private. Each edge on its own offers no new public circuit.
-- This conclusion depends on the observation boundary.
module Circuit where
  data Package : Set where
    empty write read both padded : Package

  data Port : Set where
    external internal : Port

  flip : Bool → Bool
  flip false = true
  flip true = false

  Write Read : Package → Set
  Write empty = ⊥
  Write read = ⊥
  Write _ = ⊤
  Read empty = ⊥
  Read write = ⊥
  Read _ = ⊤

  -- A public program is a finite path in the offered graph. Its action
  -- is computed by path evaluation. Empty programs execute identity.
  data Path (p : Package) : Port → Port → (Bool → Bool) → Set where
    stop : ∀ {u} → Path p u u (λ b → b)
    put : ∀ {v f} → Write p → Path p internal v f → Path p external v f
    get : ∀ {v f} → Read p → Path p external v f → Path p internal v (λ b → f (flip b))

  spec : TestSuite
  spec = record
    { Test = ⊤ ; Answer = λ _ → Bool → Bool
    ; Equations = λ _ f → ∀ b → f b ≡ flip b }
  open TestSuite spec

  obs : Package → ⊤ → Set
  obs p = Executes (λ q f law → Path p external external f)

  -- Without BOTH edges only the identity path is possible. It has the
  -- desired type, but fails the computation law on the same answer.
  required : ∀ {p} → obs p tt → Write p × Read p
  required (_ , (eq , stop)) = ⊥-elim (distinct (eq false))
    where
    distinct : ¬ (false ≡ true)
    distinct ()
  required (_ , (_ , put w (get r rest))) = w , r

  no-old : ¬ obs empty tt
  no-old w = _×_.proj₁ (required {empty} w)

  success : obs both tt
  success = flip , ((λ _ → refl) , put tt (get tt stop))

  delta : Package → ⊤ → Set
  delta p = Gain (obs empty) (obs p)

  -- One public gain, burden two, d = 2. A redundant clause retains
  -- the same observation with higher burden.
  apart : ⊤ → ⊤ → Set
  apart _ _ = ⊥

  count : Count apart (delta both) 1
  count = record
    { representatives =
        (λ _ → tt) , ((λ _ → success , no-old) , λ { fzero fzero ne → ne refl })
    ; number = λ _ _ → fzero ; separates = λ _ _ _ _ () }

  cost : Package → Nat
  cost both = 2
  cost padded = 3
  cost empty = 0
  cost _ = 1

  enough : Package → Set
  enough p = Productive (obs empty) (obs p) × Scaled apart 2 (delta p) (cost p)

  joint : enough both
  joint = (tt , (success , no-old)) , _×_.proj₂ (Count.exact count 2 2) ≤-refl

  -- At d = 1 this same two-edge extension is too costly.
  tighter : ¬ Scaled apart 1 (delta both) 2
  tighter yes with _×_.proj₁ (Count.exact count 1 2) yes
  ... | s≤s ()

  -- Proper is containment of a strictly smaller package. The offer
  -- 'padded' represents the pair plus an inert alias.
  Proper : Package → Package → Set
  Proper x y = cost x < cost y

  prime-pair : Prime Proper enough both
  prime-pair empty _ (g , _) = rollback (λ q w → w) g
  prime-pair read _ ((tt , (w , _)) , _) = _×_.proj₁ (required {read} w)
  prime-pair write _ ((tt , (w , _)) , _) = _×_.proj₂ (required {write} w)
  prime-pair both (s≤s (s≤s ())) _
  prime-pair padded (s≤s (s≤s ())) _

  padding-fails : ¬ Prime Proper enough padded
  padding-fails p = p both ≤-refl joint

  pair-better : Dominates (delta both) (delta padded) 2 3
  pair-better = strict-burden
    ((λ _ _ → success , no-old) , s≤s (s≤s z≤n)) ≤-refl

  -- Give the single question two names. Counting the two spellings
  -- separately would incorrectly clear the tighter threshold.
  aliases : Recoding ⊤ Bool
  aliases = record
    { Match = λ _ _ → ⊤ ; forward = λ _ → false , tt ; backward = λ _ → tt , tt }

  duplicate : Bool → Set
  duplicate _ = delta both tt

  same : Recoding.Same aliases (delta both) duplicate
  same _ _ _ = (λ w → w) , (λ w → w)

  still-too-costly : ¬ Scaled (λ _ _ → ⊥) 1 duplicate 2
  still-too-costly paid = tighter (_×_.proj₂
    (Threshold.invariant aliases apart (λ _ _ → ⊥) 1 2
      (λ _ _ _ _ _ _ → (λ x → x) , (λ x → x)) same) paid)

  spurious-pass : Scaled (λ x y → ¬ (x ≡ y)) 1 duplicate 2
  spurious-pass = 2 , (≤-refl , name , ((λ _ → success , no-old) , sep))
    where
    name : Fin 2 → Bool
    name fzero = false
    name (fsuc fzero) = true
    sep : ∀ i j → ¬ (i ≡ j) → ¬ (name i ≡ name j)
    sep fzero fzero ne _ = ne refl
    sep fzero (fsuc fzero) _ ()
    sep (fsuc fzero) fzero _ ()
    sep (fsuc fzero) (fsuc fzero) ne _ = ne refl
