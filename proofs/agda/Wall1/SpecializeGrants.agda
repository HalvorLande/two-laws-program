{-# OPTIONS --safe --without-K #-}

-- Coherent grant sets for the six CRP-1 rules. A nonempty set has
-- Universe, a prefix of Unit formation / introduction / elimination,
-- and any subset of Functions and Sums. A query checks coverage only.
module Wall1.SpecializeGrants where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.SelfContainmentGenerativity using
  (Fin; fzero; fsuc; _≤_; fin-inj-le; Injective; ¬_; ⊥-elim; _⊎_; inl; inr; sym; trans; cong)

data Stage : Set where
  base form intro elim : Stage

data World : Set where
  none : World
  grants : Stage → Bool → Bool → World

universe formation introduction elimination functions sums full : World
universe = grants base false false
formation = grants form false false
introduction = grants intro false false
elimination = grants elim false false
functions = grants base true false
sums = grants base false true
full = grants elim true true

infixr 4 _and_
_and_ : Bool → Bool → Bool
false and _ = false
true and x = x

private
  _or_ : Bool → Bool → Bool
  true or _ = true
  false or x = x

  bit : Bool → Bool → Bool
  bit false _ = true
  bit true x = x

  fits : Stage → Stage → Bool
  fits base _ = true
  fits form base = false
  fits form _ = true
  fits intro base = false
  fits intro form = false
  fits intro _ = true
  fits elim elim = true
  fits elim _ = false

  max : Stage → Stage → Stage
  max base y = y
  max form base = form
  max form y = y
  max intro elim = elim
  max intro _ = intro
  max elim _ = elim

gate : World → World → Bool
gate none _ = true
gate (grants _ _ _) none = false
gate (grants a f s) (grants b g t) = fits a b and bit f g and bit s t

infixl 6 _∪_
_∪_ : World → World → World
none ∪ y = y
x ∪ none = x
grants a f s ∪ grants b g t = grants (max a b) (f or g) (s or t)

-- Reflection for the 17 worlds. The guard, transitivity and union
-- checks below cover all 17³ inputs, including empty permission.
private
  first : ∀ {a b} → (a and b) ≡ true → a ≡ true
  first {true} p = refl

  second : ∀ {a b} → (a and b) ≡ true → b ≡ true
  second {true} p = p

  flags : (Bool → Bool) → Bool
  flags p = p false and p true

  all-flags : ∀ p → flags p ≡ true → ∀ x → p x ≡ true
  all-flags p e false = first {a = p false} e
  all-flags p e true = second {a = p false} e

  lanes : (Stage → Bool) → Bool
  lanes p = p base and p form and p intro and p elim

  all-lanes : ∀ p → lanes p ≡ true → ∀ x → p x ≡ true
  all-lanes p e base = first {a = p base} e
  all-lanes p e form = first {a = p form} (second {a = p base} e)
  all-lanes p e intro = first {a = p intro} (second {a = p form} (second {a = p base} e))
  all-lanes p e elim = second {a = p intro} (second {a = p form} (second {a = p base} e))

  each : (World → Bool) → Bool
  each p = p none and lanes λ d → flags λ f → flags λ s → p (grants d f s)

  all : ∀ p → each p ≡ true → ∀ w → p w ≡ true
  all p e none = first {a = p none} e
  all p e (grants d f s) =
    all-flags (λ s → p (grants d f s)) (all-flags (λ g → flags (λ s → p (grants d g s)))
      (all-lanes (λ a → flags (λ g → flags (λ s → p (grants a g s))))
        (second {a = p none} e) d) f) s

  equal : Bool → Bool → Bool
  equal false false = true
  equal true true = true
  equal _ _ = false

  sound : ∀ a b → equal a b ≡ true → a ≡ b
  sound true true h = refl
  sound false false h = refl

  table : ∀ (f : World → World → World → Bool) →
          each (λ x → each (λ y → each (f x y))) ≡ true →
          ∀ x y z → f x y z ≡ true
  table f e x y = all (f x y) (all (λ j → each (f x j))
    (all (λ i → each (λ j → each (f i j))) e x) y)

covers : ∀ x → gate x x ≡ true
covers = all (λ x → gate x x) refl

union : ∀ x y z → gate (x ∪ y) z ≡ (gate x z and gate y z)
union x y z = sound _ _ (table
  (λ a b c → equal (gate (a ∪ b) c) (gate a c and gate b c)) refl x y z)

weaken : ∀ x y z → gate x y ≡ true → gate y z ≡ true → gate x z ≡ true
weaken x y z e h = finish (gate x y) (gate y z) e h (table
  (λ a b c → bit (gate a b and gate b c) (gate a c)) refl x y z)
  where
  finish : ∀ i j → i ≡ true → j ≡ true → bit (i and j) (gate x z) ≡ true → gate x z ≡ true
  finish true true refl refl t = t

-- Each omitted rule determines the largest coherent world lacking it.
-- Order the queries by Universe, the three Unit rules, Functions, Sums.
pattern U = fzero
pattern T = fsuc fzero
pattern I = fsuc (fsuc fzero)
pattern E = fsuc (fsuc (fsuc fzero))
pattern F = fsuc (fsuc (fsuc (fsuc fzero)))
pattern S = fsuc (fsuc (fsuc (fsuc (fsuc fzero))))

omit more : Fin 6 → World
omit U = none
omit T = grants base true true
omit I = grants form true true
omit E = grants intro true true
omit F = grants elim false true
omit S = grants elim true false
more U = universe
more T = omit I
more I = omit E
more E = full
more F = full
more S = full

private
  code : World → Fin 6
  code none = U
  code (grants base _ _) = T
  code (grants form _ _) = I
  code (grants intro _ _) = E
  code (grants elim false _) = F
  code (grants elim true _) = S

  decode : ∀ i → code (omit i) ≡ i
  decode U = refl
  decode T = refl
  decode I = refl
  decode E = refl
  decode F = refl
  decode S = refl

  apart : ∀ i → ¬ (omit i ≡ more i)
  apart U ()
  apart T ()
  apart I ()
  apart E ()
  apart F ()
  apart S ()

  -- These two adjacent costs can be distinguished by just one world.
  only : ∀ i q → ¬ (gate (omit i) q ≡ gate (more i) q) → q ≡ omit i
  only U none h = refl
  only U (grants _ _ _) h = ⊥-elim (h refl)
  only T none h = ⊥-elim (h refl)
  only T (grants base false _) h = ⊥-elim (h refl)
  only T (grants base true false) h = ⊥-elim (h refl)
  only T (grants base true true) h = refl
  only T (grants form _ _) h = ⊥-elim (h refl)
  only T (grants intro _ _) h = ⊥-elim (h refl)
  only T (grants elim _ _) h = ⊥-elim (h refl)
  only I none h = ⊥-elim (h refl)
  only I (grants base _ _) h = ⊥-elim (h refl)
  only I (grants form false _) h = ⊥-elim (h refl)
  only I (grants form true false) h = ⊥-elim (h refl)
  only I (grants form true true) h = refl
  only I (grants intro _ _) h = ⊥-elim (h refl)
  only I (grants elim _ _) h = ⊥-elim (h refl)
  only E none h = ⊥-elim (h refl)
  only E (grants base _ _) h = ⊥-elim (h refl)
  only E (grants form _ _) h = ⊥-elim (h refl)
  only E (grants intro false _) h = ⊥-elim (h refl)
  only E (grants intro true false) h = ⊥-elim (h refl)
  only E (grants intro true true) h = refl
  only E (grants elim _ _) h = ⊥-elim (h refl)
  only F none h = ⊥-elim (h refl)
  only F (grants base _ _) h = ⊥-elim (h refl)
  only F (grants form _ _) h = ⊥-elim (h refl)
  only F (grants intro _ _) h = ⊥-elim (h refl)
  only F (grants elim false false) h = ⊥-elim (h refl)
  only F (grants elim false true) h = refl
  only F (grants elim true false) h = ⊥-elim (h refl)
  only F (grants elim true true) h = ⊥-elim (h refl)
  only S none h = ⊥-elim (h refl)
  only S (grants base _ _) h = ⊥-elim (h refl)
  only S (grants form _ _) h = ⊥-elim (h refl)
  only S (grants intro _ _) h = ⊥-elim (h refl)
  only S (grants elim false false) h = ⊥-elim (h refl)
  only S (grants elim false true) h = ⊥-elim (h refl)
  only S (grants elim true false) h = refl
  only S (grants elim true true) h = ⊥-elim (h refl)

  negate : Bool → Bool
  negate false = true
  negate true = false

  rebuild : Bool → Bool → Bool → Bool → Bool → Bool → World
  rebuild true _ _ _ _ _ = none
  rebuild false true _ _ f s = grants base (negate f) (negate s)
  rebuild false false true _ f s = grants form (negate f) (negate s)
  rebuild false false false true f s = grants intro (negate f) (negate s)
  rebuild false false false false f s = grants elim (negate f) (negate s)

  recover : World → World
  recover a = rebuild (q U) (q T) (q I) (q E) (q F) (q S)
    where q = λ i → gate a (omit i)

  fixed : ∀ a → recover a ≡ a
  fixed none = refl
  fixed (grants base false false) = refl
  fixed (grants base false true) = refl
  fixed (grants base true false) = refl
  fixed (grants base true true) = refl
  fixed (grants form false false) = refl
  fixed (grants form false true) = refl
  fixed (grants form true false) = refl
  fixed (grants form true true) = refl
  fixed (grants intro false false) = refl
  fixed (grants intro false true) = refl
  fixed (grants intro true false) = refl
  fixed (grants intro true true) = refl
  fixed (grants elim false false) = refl
  fixed (grants elim false true) = refl
  fixed (grants elim true false) = refl
  fixed (grants elim true true) = refl

test-all : ∀ a b → (∀ i → gate a (omit i) ≡ gate b (omit i)) → a ≡ b
test-all a b h = trans (sym (fixed a)) (trans proof (fixed b))
  where
  proof : recover a ≡ recover b
  proof rewrite h U | h T | h I | h E | h F | h S = refl

unique : ∀ a b → (∀ w → gate a w ≡ gate b w) → a ≡ b
unique a b h = test-all a b (λ i → h (omit i))

-- For a known baseline b, only compare costs above that baseline.
-- Queries are fixed in advance, with a yes/no answer for each world.
private variable n k : Nat
Separates : World → (Fin n → World) → Set
Separates b q = ∀ x y → gate b x ≡ true → gate b y ≡ true →
                (∀ i → gate x (q i) ≡ gate y (q i)) → x ≡ y

private
  find : (p q : Fin n → Bool) →
    (∀ i → p i ≡ q i) ⊎ (Σ (Fin n) λ i → ¬ (p i ≡ q i))
  find {zero} p q = inl λ ()
  find {suc n} p q with find (λ i → p (fsuc i)) (λ i → q (fsuc i))
  ... | inr (i , ne) = inr (fsuc i , ne)
  ... | inl tail with p fzero in a | q fzero in b
  ...   | true | true = inl λ { fzero → trans a (sym b) ; (fsuc j) → tail j }
  ...   | false | false = inl λ { fzero → trans a (sym b) ; (fsuc j) → tail j }
  ...   | true | false = inr (fzero , λ e → clash (trans (sym a) (trans e b)))
    where clash : ¬ (true ≡ false)
          clash ()
  ...   | false | true = inr (fzero , λ e → clash (trans (sym a) (trans e b)))
    where clash : ¬ (false ≡ true)
          clash ()

mandatory : ∀ b (q : Fin n → World) → Separates b q →
            ∀ i → gate b (omit i) ≡ true → gate b (more i) ≡ true →
            Σ (Fin n) λ j → q j ≡ omit i
mandatory b q det i lo hi with find (λ j → gate (omit i) (q j)) (λ j → gate (more i) (q j))
... | inl h = ⊥-elim (apart i (det (omit i) (more i) lo hi h))
... | inr (j , h) = j , only i (q j) h

private
  lower : ∀ b (q : Fin n → World) → Separates b q →
          (p : Fin k → Fin 6) → Injective p →
          (∀ i → gate b (omit (p i)) ≡ true) →
          (∀ i → gate b (more (p i)) ≡ true) → k ≤ n
  lower b q h p inj x y = fin-inj-le (λ i → fst (place i))
    (λ {i} {j} e → inj (trans (sym (recover-place i))
       (trans (cong (λ t → code (q t)) e) (recover-place j))))
    where
    place = λ i → mandatory b q h (p i) (x i) (y i)
    recover-place : ∀ i → code (q (fst (place i))) ≡ p i
    recover-place i = trans (cong code (snd (place i))) (decode (p i))

six : Separates none omit
six a b _ _ = test-all a b

six-needed : ∀ (q : Fin n → World) → Separates none q → 6 ≤ n
six-needed {n} q det = lower none q det (λ i → i) (λ e → e) (λ _ → refl) (λ _ → refl)

-- Generated transport contains a universe. This removes exactly the
-- empty-world test. All five remaining omission queries grant Universe.
above : Fin 5 → World
above i = omit (fsuc i)

five : Separates universe above
five none y () h eq
five (grants _ _ _) none _ () eq
five x@(grants _ _ _) y@(grants _ _ _) p q eq =
  test-all x y (λ { fzero → refl ; (fsuc i) → eq i })

five-legal : ∀ i → gate universe (above i) ≡ true
five-legal fzero = refl
five-legal (fsuc fzero) = refl
five-legal (fsuc (fsuc fzero)) = refl
five-legal (fsuc (fsuc (fsuc fzero))) = refl
five-legal (fsuc (fsuc (fsuc (fsuc fzero)))) = refl

private
  inject : ∀ {i j : Fin n} → fsuc i ≡ fsuc j → i ≡ j
  inject refl = refl

five-needed : ∀ (q : Fin n → World) → Separates universe q → 5 ≤ n
five-needed q det = lower universe q det fsuc inject five-legal hi
  where
  hi : ∀ (i : Fin 5) → gate universe (more (fsuc i)) ≡ true
  hi fzero = refl
  hi (fsuc fzero) = refl
  hi (fsuc (fsuc fzero)) = refl
  hi (fsuc (fsuc (fsuc fzero))) = refl
  hi (fsuc (fsuc (fsuc (fsuc fzero)))) = refl

-- With the Unit package retained, probe separately for a missing
-- Functions grant and a missing Sums grant. Both probe worlds extend it.
extra : Fin 2 → Fin 6
extra i = fsuc (fsuc (fsuc (fsuc i)))

remaining : Fin 2 → World
remaining i = omit (extra i)

two-legal : ∀ i → gate elimination (remaining i) ≡ true
two-legal fzero = refl
two-legal (fsuc fzero) = refl

two : Separates elimination remaining
two none _ () _ _
two (grants base _ _) _ () _ _
two (grants form _ _) _ () _ _
two (grants intro _ _) _ () _ _
two (grants elim _ _) none _ () _
two (grants elim _ _) (grants base _ _) _ () _
two (grants elim _ _) (grants form _ _) _ () _
two (grants elim _ _) (grants intro _ _) _ () _
two x@(grants elim _ _) y@(grants elim _ _) p q eq = test-all x y λ where
  U → refl
  T → refl
  I → refl
  E → refl
  F → eq fzero
  S → eq (fsuc fzero)

two-needed : ∀ (q : Fin n → World) → Separates elimination q → 2 ≤ n
two-needed q det = lower elimination q det extra
  (λ e → inject (inject (inject (inject e)))) two-legal
  (λ { fzero → refl ; (fsuc fzero) → refl })
