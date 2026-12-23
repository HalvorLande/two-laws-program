{-# OPTIONS --safe --without-K #-}

-- Plain Law 0 and a finite price of area. This replaces the route in
-- HorizonGrowth.agda, which needed the strengthened law and an extra
-- premise about how held types are stored.
--
--   1. Law 0 keeps a choice open at every point, and histories that
--      differ never meet again. So after k choices there are at least
--      2^k different states.
--   2. If an area allows only finitely many states, then no horizon
--      stays below a final size on all histories. At most as many
--      histories stay below it as it allows states.
--   3. Law 0 also keeps every two viewers in touch, on every history.
--   4. If only somebody has to be able to measure what is held, and
--      only by the simplest tests, some viewer's horizon still outgrows
--      every bound.
--   5. Nothing more follows. Any horizon that outgrows every bound,
--      however slowly, leaves room for choices without end. And the
--      demands have a model.
module Opus.OpenEnded where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.SelfContainmentGenerativity
  using (⊥; ⊥-elim; ¬_; _×_; _,_; _⊎_; inl; inr; cong; sym; trans; subst
        ; _≤_; z≤n; s≤s; ≤-refl; ≤-trans; _<_; Fin; fzero; fsuc; fsuc-inj
        ; fin-inj-le; Iso; iso-to-inj)
open import Wall1.LawZero
open import Wall1.LawZeroStrong
  using (Holdings; Measures; Stores; Growing; module Grown)
open import Wall1.FlatHistory using (log; height; push; path; written; load) renaming (size to length)
import Wall1.DiscreteGrowth as D

------------------------------------------------------------------------
-- Counting

private
  irreflexive : ∀ {n} → ¬ (suc n ≤ n)
  irreflexive (s≤s p) = irreflexive p

  step : ∀ {n} → n ≤ suc n
  step {zero} = z≤n
  step {suc n} = s≤s step

  add-left : ∀ m {n} → n ≤ m + n
  add-left zero = ≤-refl
  add-left (suc m) = ≤-trans (add-left m) step

  add-right : ∀ m {n} → m ≤ m + n
  add-right zero = z≤n
  add-right (suc m) = s≤s (add-right m)

  compare : ∀ a b → (a ≤ b) ⊎ (b < a)
  compare zero b = inl z≤n
  compare (suc a) zero = inr (s≤s z≤n)
  compare (suc a) (suc b) with compare a b
  ... | inl p = inl (s≤s p)
  ... | inr p = inr (s≤s p)

  last-or-before : ∀ {i k} → i < suc k → (i ≡ k) ⊎ (i < k)
  last-or-before {zero} {zero} _ = inl refl
  last-or-before {zero} {suc k} _ = inr (s≤s z≤n)
  last-or-before {suc i} {zero} (s≤s ())
  last-or-before {suc i} {suc k} (s≤s p) with last-or-before p
  ... | inl e = inl (cong suc e)
  ... | inr q = inr (s≤s q)

  half : ∀ m {n} → Fin (m + n) → Fin m ⊎ Fin n
  half zero j = inr j
  half (suc m) fzero = inl fzero
  half (suc m) (fsuc i) with half m i
  ... | inl j = inl (fsuc j)
  ... | inr j = inr j

  glue : ∀ m {n} → Fin m ⊎ Fin n → Fin (m + n)
  glue (suc m) (inl fzero) = fzero
  glue (suc m) (inl (fsuc i)) = fsuc (glue m (inl i))
  glue zero (inr j) = j
  glue (suc m) (inr j) = fsuc (glue m (inr j))

  glue-half : ∀ m {n} (i : Fin (m + n)) → glue m (half m i) ≡ i
  glue-half zero i = refl
  glue-half (suc m) fzero = refl
  glue-half (suc m) (fsuc i) with half m i | glue-half m i
  ... | inl j | e = cong fsuc e
  ... | inr j | e = cong fsuc e

  half-glue : ∀ m {n} (x : Fin m ⊎ Fin n) → half m (glue m x) ≡ x
  half-glue (suc m) (inl fzero) = refl
  half-glue (suc m) {n} (inl (fsuc i)) with half m (glue m {n} (inl i)) | half-glue m {n} (inl i)
  ... | _ | refl = refl
  half-glue zero (inr j) = refl
  half-glue (suc m) (inr j) with half m (glue m (inr j)) | half-glue m (inr j)
  ... | _ | refl = refl

  either : ∀ c {P Q : Fin c → Set} → (∀ i → P i ⊎ Q i) → (∀ i → P i) ⊎ Σ (Fin c) Q
  either zero d = inl λ ()
  either (suc c) d with d fzero | either c (λ i → d (fsuc i))
  ... | inr q | _ = inr (fzero , q)
  ... | inl _ | inr (i , q) = inr (fsuc i , q)
  ... | inl p | inl ps = inl λ { fzero → p ; (fsuc i) → ps i }

-- 2^k, and the 2^k different ways to make the first k choices.
pow : Nat → Nat
pow zero = 1
pow (suc k) = pow k + pow k

private
  positive : ∀ k → 1 ≤ pow k
  positive zero = s≤s z≤n
  positive (suc k) = ≤-trans (positive k) (add-right (pow k))

below-pow : ∀ k → k < pow k
below-pow zero = s≤s z≤n
below-pow (suc k) = ≤-trans (s≤s (below-pow k)) (more (positive k))
  where
  more : ∀ {m n} → 1 ≤ m → suc n ≤ m + n
  more {suc m} {n} _ = s≤s (add-left m)

Choices = Nat → Bool

word : ∀ k → Fin (pow k) → Choices
spell : ∀ k → Fin (pow k) ⊎ Fin (pow k) → Choices
word zero _ _ = false
word (suc k) i = spell k (half (pow k) i)
spell k (inl i) zero = false
spell k (inr i) zero = true
spell k (inl i) (suc n) = word k i n
spell k (inr i) (suc n) = word k i n

Differ : Nat → Choices → Choices → Set
Differ k f g = Σ Nat λ n → (n < k) × ¬ (f n ≡ g n)

all-different : ∀ k i j → ¬ (i ≡ j) → Differ k (word k i) (word k j)
all-different zero fzero fzero ne = ⊥-elim (ne refl)
all-different (suc k) i j ne = go (half (pow k) i) (half (pow k) j)
  λ e → ne (trans (sym (glue-half (pow k) i)) (trans (cong (glue (pow k)) e) (glue-half (pow k) j)))
  where
  go : ∀ x y → ¬ (x ≡ y) → Differ (suc k) (spell k x) (spell k y)
  go (inl a) (inr b) _ = 0 , s≤s z≤n , λ ()
  go (inr a) (inl b) _ = 0 , s≤s z≤n , λ ()
  go (inl a) (inl b) ne with all-different k a b (λ e → ne (cong inl e))
  ... | n , lt , d = suc n , s≤s lt , d
  go (inr a) (inr b) ne with all-different k a b (λ e → ne (cong inr e))
  ... | n , lt , d = suc n , s≤s lt , d

------------------------------------------------------------------------
-- 1. Law 0 makes room for every sequence of choices, and keeps them apart

module _ {W : World} (L : Law0 W) where
  open World W renaming (State to Stage)
  open Law0 L
  open Setting setting

  private
    bit : (x y : Bool) → (x ≡ y) ⊎ ((z : Bool) → ¬ (z ≡ x) → z ≡ y)
    bit false false = inl refl
    bit true true = inl refl
    bit false true = inr λ { false ne → ⊥-elim (ne refl) ; true _ → refl }
    bit true false = inr λ { true ne → ⊥-elim (ne refl) ; false _ → refl }

    start : Σ Run Lawful
    start with FiniteViewpoints.sighted viewpoints one 0
    ... | r , _ , ok , _ = r , ok

    steer : ∀ r → Lawful r → ∀ n b → Σ Run λ q → Lawful q ×
      ((∀ i → i < n → q i ≡ r i) × (writes (q n) ≡ b))
    steer r ok n b with bit (writes (r n)) b
    ... | inl e = r , ok , (λ _ _ → refl) , e
    ... | inr other with OpenChoices.tie choices r ok n
    ...   | q , ok' , same , ne = q , ok' , same , other _ ne

  -- A lawful history that makes the first k choices as prescribed.
  follow : ∀ (f : Choices) k → Σ Run λ r → Lawful r × (∀ i → i < k → writes (r i) ≡ f i)
  follow f zero = fst start , snd start , λ _ ()
  follow f (suc k) with follow f k
  ... | r , ok , fits with steer r ok k (f k)
  ...   | q , ok' , same , now = q , ok' , λ i lt → on i (last-or-before lt)
    where
    on : ∀ i → (i ≡ k) ⊎ (i < k) → writes (q i) ≡ f i
    on i (inl refl) = now
    on i (inr lt) = trans (cong writes (same i lt)) (fits i lt)

  -- The state in which it ends up.
  arrive : Choices → Nat → Stage
  arrive f k = at (fst (follow f k)) k

  apart : ∀ k f g → Differ k f g → ¬ (arrive f k ≡ arrive g k)
  apart k f g (n , lt , d) with follow f k | follow g k
  ... | r , ok , p | q , ok' , p' = OpenChoices.settled choices r q ok ok' n
    (λ e → d (trans (sym (p n lt)) (trans e (p' n lt)))) k lt

  Reached : Stage → Set
  Reached s = Σ Run λ r → Lawful r × Σ Nat λ n → at r n ≡ s

  arrived : ∀ f k → Reached (arrive f k)
  arrived f k with follow f k
  ... | r , ok , _ = r , ok , k , refl

  ----------------------------------------------------------------------
  -- 2. With a finite price of area, the horizon has no final size

  -- The states that can occur within area a number at most `states a`.
  record Counts (area : Stage → Nat) (states : Nat → Nat) : Set where
    field
      label : ∀ a s → Reached s → area s ≤ a → Fin (states a)
      tells : ∀ a s t p q p' q' → label a s p q ≡ label a t p' q' → s ≡ t

  module _ {area states} (C : Counts area states) where
    open Counts C

    -- However many choices have been made, only a fixed number of
    -- histories can have stayed within a given area.
    few : ∀ k a {c} (g : Fin c → Choices) → (∀ i j → ¬ (i ≡ j) → Differ k (g i) (g j)) →
      (∀ i → area (arrive (g i) k) ≤ a) → c ≤ states a
    few k a {c} g distinct small = fin-inj-le name name-inj
      where
      name : Fin c → Fin (states a)
      name i = label a (arrive (g i) k) (arrived (g i) k) (small i)
      name-inj : ∀ {i j} → name i ≡ name j → i ≡ j
      name-inj {i} {j} e with D.fin-eq i j
      ... | inl same = same
      ... | inr ne = ⊥-elim (apart k (g i) (g j) (distinct i j ne) (tells a _ _ _ _ _ _ e))

    -- So once 2^k exceeds that number, some history has outgrown it.
    outgrown : ∀ a k → states a < pow k → Σ Choices λ f → a < area (arrive f k)
    outgrown a k big with either (pow k) (λ i → compare (area (arrive (word k i) k)) a)
    ... | inr (i , beyond) = word k i , beyond
    ... | inl small = ⊥-elim (irreflexive
      (≤-trans big (few k a (word k) (all-different k) small)))

    no-final-size : ∀ a → ¬ (∀ r → Lawful r → ∀ n → area (at r n) ≤ a)
    no-final-size a small with outgrown a (states a) (below-pow (states a))
    ... | f , beyond with follow f (states a)
    ...   | r , ok , _ = irreflexive (≤-trans beyond (small r ok (states a)))

  ----------------------------------------------------------------------
  -- 3. No two viewers are ever finally out of touch

  -- `Reaches r n m`: something from event n can arrive at event m. The
  -- premise is only that whoever must repeat a record has been reached.
  -- Of the clause on living measures only this is used, so it does not
  -- matter whether one claim has to fit every lawful continuation.
  Meets : Set
  Meets = ∀ r → Lawful r → ∀ v w → ¬ (v ≡ w) → ∀ N → Σ Nat λ n → Σ Nat λ m → Σ (Setting.Claim setting) λ c →
    (N ≤ n) × ((n < m) × ((turn (at r n) ≡ v) × ((turn (at r m) ≡ w) × Binds r c n m)))

  in-touch : Meets → (Reaches : Run → Nat → Nat → Set) →
    (∀ {r c n m} → Lawful r → n < m → Binds r c n m → Reaches r n m) →
    ∀ r → Lawful r → ∀ v w → ¬ (v ≡ w) → ∀ N → Σ Nat λ n → Σ Nat λ m →
      (N ≤ n) × ((n < m) × ((turn (at r n) ≡ v) × ((turn (at r m) ≡ w) × Reaches r n m)))
  in-touch meets Reaches carried r ok v w ne N with meets r ok v w ne N
  ... | n , m , c , late , lt , a , b , binds = n , m , late , lt , a , b , carried ok lt binds

-- Being settled is what costs room. Here there are only two states, and
-- both choices stay open for ever, because old choices are forgotten.
module Forgetful where
  world : World
  world = record { State = Bool ; Act = Bool ; begin = false ; writes = λ b → b
                 ; grow = λ _ b → b ; Legal = λ _ _ → Bool }
  open World world

  other : Bool → Bool
  other false = true
  other true = false

  change : Nat → Run → Run
  change zero r zero = other (r zero)
  change zero r (suc i) = r (suc i)
  change (suc n) r zero = r zero
  change (suc n) r (suc i) = change n (λ j → r (suc j)) i

  open-for-ever : ∀ r → Lawful r → ∀ n → Σ Run λ q → Lawful q ×
    ((∀ i → i < n → q i ≡ r i) × ¬ (writes (q n) ≡ writes (r n)))
  open-for-ever r ok n = change n r , (λ _ → true) , before n r , now n r
    where
    before : ∀ n r i → i < n → change n r i ≡ r i
    before (suc n) r zero _ = refl
    before (suc n) r (suc i) (s≤s lt) = before n (λ j → r (suc j)) i lt
    differs : ∀ b → ¬ (other b ≡ b)
    differs false ()
    differs true ()
    now : ∀ n r → ¬ (change n r n ≡ r n)
    now zero r = differs (r zero)
    now (suc n) r = now n (λ j → r (suc j))

------------------------------------------------------------------------
-- 4. The strengthened law, weakened as far as possible

-- B holds only the simplest tests on A: "is it x?", and "no".
record Tests (A B : Set) : Set where
  field
    is : A → B
    no : B
    apply : B → A → Bool
    yes : ∀ x → apply (is x) x ≡ true
    only : ∀ x y → apply (is x) y ≡ true → x ≡ y
    never : ∀ y → apply no y ≡ false

-- They already take more room than A.
tests-bigger : ∀ {A B a b} → Iso A (Fin a) → Iso B (Fin b) → Tests A B → suc a ≤ b
tests-bigger {A} {B} {a} {b} α β T = fin-inj-le row row-inj
  where
  open Tests T
  open Iso
  absurd : ¬ (false ≡ true)
  absurd ()
  test : Fin (suc a) → B
  test fzero = no
  test (fsuc i) = is (from α i)
  row : Fin (suc a) → Fin b
  row i = to β (test i)
  hit : ∀ i t → row (fsuc i) ≡ row t → apply (test t) (from α i) ≡ true
  hit i t e = trans (cong (λ q → apply q (from α i)) (sym (iso-to-inj β e))) (yes (from α i))
  row-inj : ∀ {i j} → row i ≡ row j → i ≡ j
  row-inj {fzero} {fzero} _ = refl
  row-inj {fzero} {fsuc j} e = ⊥-elim (absurd (trans (sym (never _)) (hit j fzero (sym e))))
  row-inj {fsuc i} {fzero} e = ⊥-elim (absurd (trans (sym (never _)) (hit i fzero e)))
  row-inj {fsuc i} {fsuc j} e = cong fsuc (trans (sym (to-from α i))
    (trans (cong (to α) (sym (only _ _ (hit i (fsuc j) e)))) (to-from α j)))

module _ {W : World} {S : Setting W} (H : Holdings S) where
  open World W
  open Setting S
  open Holdings H

  -- Viewers may come and go. Somebody always holds something, and what
  -- is held can later be tested by somebody.
  record Together : Set where
    field
      someone : ∀ r → Lawful r → ∀ N → Σ Nat λ n → (N ≤ n) × Item (at r n)
      passed-on : ∀ r → Lawful r → ∀ n (A : Item (at r n)) →
        Σ Nat λ m → (n ≤ m) × Σ (Item (at r m)) λ B → Tests (Of A) (Of B)

  module _ (T : Together) where
    grows : ∀ r → Lawful r → ∀ k N → Σ Nat λ m → (N ≤ m) × Σ (Item (at r m)) λ A → k ≤ size (snd A)
    grows r ok zero N with Together.someone T r ok N
    ... | m , le , A = m , le , A , z≤n
    grows r ok (suc k) N with grows r ok k N
    ... | n , le , A , big with Together.passed-on T r ok n A
    ...   | m , le' , B , tests = m , ≤-trans le le' , B ,
      ≤-trans (s≤s big) (tests-bigger (finite (snd A)) (finite (snd B)) tests)

    -- Each viewer has a horizon, and what one viewer holds must fit
    -- within its own. Then the horizons have no common final size.
    no-common-size : (area : ∀ s → Viewer → Nat) (states : Nat → Nat) →
      (∀ {a b} → a ≤ b → states a ≤ states b) →
      (∀ {s v} (A : Held s v) → size A ≤ states (area s v)) →
      ∀ r → Lawful r → ∀ limit → ¬ (∀ n v → area (at r n) v ≤ limit)
    no-common-size area states more fits r ok limit small with grows r ok (suc (states limit)) 0
    ... | m , _ , (v , A) , big = irreflexive (≤-trans big (≤-trans (fits A) (more (small m v))))

-- This asks for less than the strengthened law does.
weaker : ∀ {A B a} → Iso A (Fin a) → Measures A B → Tests A B
weaker {A} {B} α M = record
  { is = λ x → close (same x) ; no = close (λ _ → false) ; apply = apply
  ; yes = λ x → trans (beta (same x) x) (itself x)
  ; only = λ x y e → found x y (trans (sym (beta (same x) y)) e)
  ; never = λ y → beta (λ _ → false) y }
  where
  open Stores M
  same : A → A → Bool
  same x y with D.fin-eq (Iso.to α x) (Iso.to α y)
  ... | inl _ = true
  ... | inr _ = false
  itself : ∀ x → same x x ≡ true
  itself x with D.fin-eq (Iso.to α x) (Iso.to α x)
  ... | inl _ = refl
  ... | inr ne = ⊥-elim (ne refl)
  found : ∀ x y → same x y ≡ true → x ≡ y
  found x y e with D.fin-eq (Iso.to α x) (Iso.to α y)
  found x y e | inl q = iso-to-inj α q
  found x y () | inr _

------------------------------------------------------------------------
-- 5. Nothing more follows

-- `room t` is the number of choices that the horizon allows by date t.
-- If it has no upper limit, dates can be found for choices without end.
-- No minimum pace is implied.
any-pace : (room : Nat → Nat) → (∀ {s t} → s ≤ t → room s ≤ room t) →
  (∀ k → Σ Nat λ t → k ≤ room t) →
  Σ (Nat → Nat) λ date → (∀ n → date n < date (suc n)) × (∀ n → suc n ≤ room (date n))
any-pace room more endless = date , (λ n → s≤s (add-right (date n))) , enough
  where
  date : Nat → Nat
  date zero = fst (endless 1)
  date (suc n) = suc (date n + fst (endless (suc (suc n))))
  enough : ∀ n → suc n ≤ room (date n)
  enough zero = snd (endless 1)
  enough (suc n) = ≤-trans (snd (endless (suc (suc n))))
    (more (≤-trans (add-left (date n)) step))

-- Conversely, whether a history outgrows every bound never depends on
-- any finite part of it. So no observation up to any date can decide it.
Endless : (Nat → Nat) → Set
Endless area = ∀ limit N → Σ Nat λ m → (N ≤ m) × (limit < area m)

only-the-future-counts : ∀ {area area' : Nat → Nat} T → (∀ n → T ≤ n → area n ≡ area' n) →
  Endless area → Endless area'
only-the-future-counts T same e limit N with e limit (T + N)
... | m , late , big = m , ≤-trans (add-left T) late ,
  subst (λ a → limit < a) (same m (≤-trans (add-right T) late)) big

-- A model of all demands: the area is the number of choices made.
model : Σ (Law0 Growing) λ L → Σ (Nat → Nat) λ states → Counts L height states
model = Grown.satisfied , states , record
  { label = λ a s _ le → code a (log s) le
  ; tells = λ { a s t p q p' q' e → trans (known s p)
      (trans (cong load (code-inj a (log s) (log t) q q' e)) (sym (known t p'))) } }
  where
  open World Growing using (at)
  states : Nat → Nat
  states zero = 1
  states (suc a) = suc (states a + states a)
  code : ∀ a (w : List Bool) → length w ≤ a → Fin (states a)
  code zero [] _ = fzero
  code (suc a) [] _ = fzero
  code (suc a) (false ∷ w) (s≤s le) = fsuc (glue (states a) (inl (code a w le)))
  code (suc a) (true ∷ w) (s≤s le) = fsuc (glue (states a) (inr (code a w le)))
  inl-inj : ∀ {A B : Set} {x y : A} → _≡_ {A = A ⊎ B} (inl x) (inl y) → x ≡ y
  inl-inj refl = refl
  inr-inj : ∀ {A B : Set} {x y : B} → _≡_ {A = A ⊎ B} (inr x) (inr y) → x ≡ y
  inr-inj refl = refl
  back : ∀ a {x y : Fin (states a) ⊎ Fin (states a)} →
    fsuc (glue (states a) x) ≡ fsuc (glue (states a) y) → x ≡ y
  back a {x} {y} e = trans (sym (half-glue (states a) x))
    (trans (cong (half (states a)) (fsuc-inj e)) (half-glue (states a) y))
  clash : ∀ {A B : Set} {x : A} {y : B} → ¬ (_≡_ {A = A ⊎ B} (inl x) (inr y))
  clash ()
  code-inj : ∀ a v w p q → code a v p ≡ code a w q → v ≡ w
  code-inj zero [] [] _ _ _ = refl
  code-inj (suc a) [] [] _ _ _ = refl
  code-inj (suc a) [] (false ∷ w) _ (s≤s _) ()
  code-inj (suc a) [] (true ∷ w) _ (s≤s _) ()
  code-inj (suc a) (false ∷ v) [] (s≤s _) _ ()
  code-inj (suc a) (true ∷ v) [] (s≤s _) _ ()
  code-inj (suc a) (false ∷ v) (false ∷ w) (s≤s p) (s≤s q) e =
    cong (false ∷_) (code-inj a v w p q (inl-inj (back a e)))
  code-inj (suc a) (true ∷ v) (true ∷ w) (s≤s p) (s≤s q) e =
    cong (true ∷_) (code-inj a v w p q (inr-inj (back a e)))
  code-inj (suc a) (false ∷ v) (true ∷ w) (s≤s p) (s≤s q) e = ⊥-elim (clash (back a e))
  code-inj (suc a) (true ∷ v) (false ∷ w) (s≤s p) (s≤s q) e = ⊥-elim (clash (sym (back a e)))
  replay : ∀ f n → path f n ≡ load (log (path f n))
  replay f zero = refl
  replay f (suc n) = trans (cong (λ s → push s (f n)) (replay f n))
    (cong load (sym (written (path f n) (f n))))
  known : ∀ s → Reached Grown.satisfied s → s ≡ load (log s)
  known s (r , ok , n , e) = subst (λ t → t ≡ load (log t)) (trans (sym (Grown.along r n)) e)
    (replay (Grown.bits r) n)
