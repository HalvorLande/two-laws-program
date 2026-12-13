{-# OPTIONS --safe --without-K #-}

module Wall1.SuffixSize where

-- In the ordered model even a single parameterized semantic client of
-- Unit cannot be curried into any small constant code. The application
-- operation may be arbitrary, but must use only the code value and its
-- argument. No eta, naturality, or monotonicity of application is used.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Unit using (tt)
open import Wall1.PointModel hiding (on)
open import Wall1.PointIso using (antisym)
open Frame
open Code
open Term
open Ext
open Ordered
open Standard

private
  variable
    a b c d e f v w : V

  sym : ∀ {a b : V} → a ≡ b → b ≡ a
  sym refl = refl

  trans : ∀ {a b c : V} → a ≡ b → b ≡ c → a ≡ c
  trans refl q = q

  absurd : {X : Set} → Empty → X
  absurd ()

  top : ∀ v → v ≤ high
  top o = least
  top low = lower (left ltop)
  top mid = left ltop
  top red = ltop
  top blue = rtop
  top high = same

-- Both later inputs have to leave the point to enable the high branch.
private
  gate : V → V → V → V
  gate o a b = a
  gate _ a b = b

  on : (v a b : V) → (v ≡ o → Empty) → gate v a b ≡ b
  on o a b ne = absurd (ne refl)
  on low _ _ _ = refl
  on mid _ _ _ = refl
  on red _ _ _ = refl
  on blue _ _ _ = refl
  on high _ _ _ = refl

  above : a ≤ b → (v : V) → a ≤ gate v a b
  above p o = same
  above p low = p
  above p mid = p
  above p red = p
  above p blue = p
  above p high = p

  gate-up : a ≤ c → b ≤ d → c ≤ d → v ≤ w → gate v a b ≤ gate w c d
  gate-up {v = o} {w = w} p q r s = chain p (above r w)
  gate-up {c = c} {d = d} {v = low} {w} p q r s rewrite on w c d (nonpoint s (λ ())) = q
  gate-up {c = c} {d = d} {v = mid} {w} p q r s rewrite on w c d (nonpoint s (λ ())) = q
  gate-up {c = c} {d = d} {v = red} {w} p q r s rewrite on w c d (nonpoint s (λ ())) = q
  gate-up {c = c} {d = d} {v = blue} {w} p q r s rewrite on w c d (nonpoint s (λ ())) = q
  gate-up {c = c} {d = d} {v = high} {w} p q r s rewrite on w c d (nonpoint s (λ ())) = q

mix : V → V → V → V
mix a b v = gate v a (gate b a high)

mixed : a ≤ c → b ≤ d → v ≤ w → mix a b v ≤ mix c d w
mixed {c = c} {d = d} p q r = gate-up p (gate-up p same (top c) q) (above (top c) d) r

Params = U (U single)

pair : V → V → Env Params
pair a b = embed Line (test a) b

client : Term (U Params) (constant unit)
value client g = mix (new (old (old g))) (new (old g)) (new g)
member client _ = tt
increasing client p = mixed (entry (base (base p))) (entry (base p)) (entry p)
canonical client {g} p rewrite last p = last (previous (previous p))

-- The ambient order has no six-element chain. Strict steps first
-- force low, then mid, then one of the colors, then high.
infix 4 _<_
record _<_ (a b : V) : Set where
  constructor strict
  field
    weak : a ≤ b
    apart : a ≡ b → Empty
open _<_

prepend : a ≤ b → b < c → a < c
prepend p (strict q ne) = strict (chain p q)
  (λ eq → ne (antisym q (change (_≤ _) eq p)))

past-zero : o < a → low ≤ a
past-zero {o} p = absurd (apart p refl)
past-zero {low} _ = same
past-zero {mid} _ = lower same
past-zero {red} _ = lower (left same)
past-zero {blue} _ = lower (right same)
past-zero {high} _ = lower (left ltop)

past-low : low < a → mid ≤ a
past-low (strict same ne) = absurd (ne refl)
past-low (strict (lower p) _) = p

past-high : high < a → Empty
past-high (strict same ne) = ne refl

past-red : red < a → a < b → Empty
past-red (strict same ne) _ = ne refl
past-red (strict ltop _) p = past-high p

past-blue : blue < a → a < b → Empty
past-blue (strict same ne) _ = ne refl
past-blue (strict rtop _) p = past-high p

past-mid : mid < a → a < b → b < c → Empty
past-mid (strict same ne) _ _ = ne refl
past-mid (strict (left p) _) q = past-red (prepend p q)
past-mid (strict (right p) _) q = past-blue (prepend p q)

short : a < b → b < c → c < d → d < e → e < f → Empty
short p q r = past-mid (prepend (past-low (prepend (past-zero (prepend least p)) q)) r)

-- Even an evaluator that accepts a membership witness cannot use it
-- to encode extra information. The model imposes thin membership.
module Obstruction (E : Code) (encode : Term Params (constant E))
    (apply : ∀ {i} → has E i → V → V)
    (computes : ∀ g v → apply (member encode g) v ≡ value client (embed Params g v)) where

  private
    equal : ∀ {i j} (p : has E i) (q : has E j) → i ≡ j →
            ∀ v → apply p v ≡ apply q v
    equal {i} p q refl v = cong (λ u → apply {i} u v) (thin E p q)

    at : V → V → V
    at a b = value encode (pair a b)

    next : a ≤ c → b ≤ d → (v : V) →
           (mix a b v ≡ mix c d v → Empty) → at a b < at c d
    next {a} {c} {b} {d} p q v ne = strict
      (increasing encode {pair a b} {pair c d} (both (both tt p) q))
      (λ eq → ne (trans (sym (computes (pair a b) v))
        (trans (equal (member encode (pair a b)) (member encode (pair c d)) eq v)
               (computes (pair c d) v))))

  impossible : Empty
  impossible = short
    (next {o} {o} {o} {low} same least low (λ ()))
    (next {o} {low} {low} {low} least same o (λ ()))
    (next {low} {mid} {low} {low} (lower same) same o (λ ()))
    (next {mid} {red} {low} {low} (left same) same o (λ ()))
    (next {red} {high} {low} {low} ltop same o (λ ()))

-- A fortiori no small code has contextual abstraction and beta for
-- all clients even at Params. Here evaluation is a genuine term in
-- the two variables e : E and v : Unit, in that order.
module Arrow (E : Code) where
  Objects = context (constant {Γ = single} E)
  Clients = Term (U Params) (constant unit)
  Answers = Term Params (constant E)
  Evaluation = Term (U Objects) (constant unit)

  read : Evaluation → ∀ {i} → has E i → V → V
  read t {i} p v = value t (embed Objects (extend tt i p) v)

  Computes : (Clients → Answers) → Evaluation → Set
  Computes abstraction t = ∀ c g v →
    read t (member (abstraction c) g) v ≡ value c (embed Params g v)

  impossible : (abstraction : Clients → Answers) (t : Evaluation) →
               Computes abstraction t → Empty
  impossible abstraction t beta-law = Obstruction.impossible E (abstraction client)
    (read t) (beta-law client)

-- Stronger test using only the two projections in a : Unit, v : Unit.
-- Constants parameterized by a require six encodings and the identity
-- requires a seventh. Even arbitrary nonmonotone assignments fail.
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import LawV2.GenericSubstitutionNaturality using (Fin)
  renaming (fzero to z; fsuc to s)

private
  -- Delete position i by swapping it with position zero, then
  -- dropping position zero. This is injective on the other positions.
  remove : ∀ {n} (i j : Fin (suc n)) → (i ≡ j → Empty) → Fin n
  remove z z ne = absurd (ne refl)
  remove (s i) z _ = i
  remove _ (s j) _ = j

  removes : ∀ {n} (i j k : Fin (suc n)) (nj : i ≡ j → Empty)
    (nk : i ≡ k → Empty) → remove i j nj ≡ remove i k nk → j ≡ k
  removes z z _ nj _ _ = absurd (nj refl)
  removes z _ z _ nk _ = absurd (nk refl)
  removes (s i) z z _ _ _ = refl
  removes (s i) z (s k) _ nk eq = absurd (nk (cong s eq))
  removes (s i) (s j) z nj _ eq = absurd (nj (cong s (back eq)))
    where
    back : ∀ {n} {u v : Fin n} → u ≡ v → v ≡ u
    back refl = refl
  removes z (s j) (s k) _ _ eq = cong s eq
  removes (s i) (s j) (s k) _ _ eq = cong s eq

  small : (n : Nat) (f : Fin (suc n) → Fin n) →
          (∀ i j → f i ≡ f j → i ≡ j) → Empty
  small zero f _ with f z
  ... | ()
  small (suc n) f inj = small n rest injective
    where
    fresh : ∀ i → f z ≡ f (s i) → Empty
    fresh i eq with inj z (s i) eq
    ... | ()

    rest : Fin (suc n) → Fin n
    rest i = remove (f z) (f (s i)) (fresh i)

    injective : ∀ i j → rest i ≡ rest j → i ≡ j
    injective i j eq with inj (s i) (s j)
      (removes (f z) (f (s i)) (f (s j)) (fresh i) (fresh j) eq)
    ... | refl = refl

  num : V → Fin 6
  num o = z
  num low = s z
  num mid = s (s z)
  num red = s (s (s z))
  num blue = s (s (s (s z)))
  num high = s (s (s (s (s z))))

  elt : Fin 6 → V
  elt z = o
  elt (s z) = low
  elt (s (s z)) = mid
  elt (s (s (s z))) = red
  elt (s (s (s (s z)))) = blue
  elt (s (s (s (s (s z))))) = high

  unnum : (v : V) → elt (num v) ≡ v
  unnum o = refl
  unnum low = refl
  unnum mid = refl
  unnum red = refl
  unnum blue = refl
  unnum high = refl

  unelt : (i : Fin 6) → num (elt i) ≡ i
  unelt z = refl
  unelt (s z) = refl
  unelt (s (s z)) = refl
  unelt (s (s (s z))) = refl
  unelt (s (s (s (s z)))) = refl
  unelt (s (s (s (s (s z))))) = refl

  numbers : num a ≡ num b → a ≡ b
  numbers {a} {b} p = trans (sym (unnum a)) (trans (cong elt p) (unnum b))

  elements : ∀ i j → elt i ≡ elt j → i ≡ j
  elements i j p with cong num p
  ... | q rewrite unelt i | unelt j = q

module Seven (E : Code) (tag : V → V) (ok : ∀ a → has E (tag a))
    (id-tag : V) (ok-id : has E id-tag)
    (apply : ∀ {i} → has E i → V → V)
    (constant-beta : ∀ a v → apply (ok a) v ≡ a)
    (identity-beta : ∀ v → apply ok-id v ≡ v) where

  private
    equal : ∀ {i j} (p : has E i) (q : has E j) → i ≡ j →
            ∀ v → apply p v ≡ apply q v
    equal {i} p q refl v = cong (λ u → apply {i} u v) (thin E p q)

    distinct : ∀ a b → tag a ≡ tag b → a ≡ b
    distinct a b eq = trans (sym (constant-beta a o))
      (trans (equal (ok a) (ok b) eq o) (constant-beta b o))

    extra : ∀ a → id-tag ≡ tag a → Empty
    extra a eq = different (trans (same-value o) (sym (same-value low)))
      where
      same-value : ∀ v → v ≡ a
      same-value v = trans (sym (identity-beta v))
        (trans (equal ok-id (ok a) eq v) (constant-beta a v))

      different : o ≡ low → Empty
      different ()

    labels : Fin 7 → Fin 6
    labels z = num id-tag
    labels (s i) = num (tag (elt i))

    inject : ∀ i j → labels i ≡ labels j → i ≡ j
    inject z z _ = refl
    inject z (s j) eq = absurd (extra (elt j) (numbers eq))
    inject (s i) z eq = absurd (extra (elt i) (sym (numbers eq)))
    inject (s i) (s j) eq =
      cong s (elements i j (distinct (elt i) (elt j) (numbers eq)))

  impossible : Empty
  impossible = small 6 labels inject

-- Both inputs to abstraction are structural terms. Identity can have
-- an arbitrary representation depending on the unused parameter a.
module Projections (E : Code) where
  Clients = Term (U Line) (constant unit)
  Answers = Term Line (constant E)

  first second : Clients
  first = reindex var forget
  second = variable-at (constant unit)

  Computes : Answers → Arrow.Evaluation E → Clients → Set
  Computes code-term t c = ∀ g v →
    Arrow.read E t (member code-term g) v ≡ value c (embed Line g v)

  impossible : (f g : Answers) (t : Arrow.Evaluation E) →
               Computes f t first → Computes g t second → Empty
  impossible f g t p q = Seven.impossible E
    (λ a → value f (test a)) (λ a → member f (test a))
    (value g (test o)) (member g (test o)) (Arrow.read E t)
    (λ a → p (test a)) (q (test o))
