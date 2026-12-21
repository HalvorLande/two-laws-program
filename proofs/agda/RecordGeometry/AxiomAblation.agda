{-# OPTIONS --safe --without-K #-}
module RecordGeometry.AxiomAblation where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)

data Empty : Set where

flip : Bool → Bool
flip false = true
flip true = false

apart : false ≡ true → Empty
apart ()

fixed : ∀ b → b ≡ flip b → Empty
fixed false ()
fixed true ()

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

chain : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
chain refl q = q

cong : ∀ {A B : Set} (f : A → B) {x y} → x ≡ y → f x ≡ f y
cong f refl = refl

-- A full binary support with both offers eligible can take either mark.
-- 'only a' and 'both a' are the four completed binary registers.
data Entry : Set where
  only both : Bool → Entry

allows : Entry → Bool → Bool
allows (both a) x = true
allows (only false) x = flip x
allows (only true) x = x

mark : Entry → Bool
mark (only a) = a
mark (both a) = a

-- The support is a whole answer function. No function extensionality:
-- give the decoder a canonical pair of answers in a fixed labelling.
record Pair : Set where
  constructor pair
  field left right : Bool

support : Entry → Pair
support h = pair (allows h false) (allows h true)

form-loss : (f : Pair → Bool) → (∀ h → f (support h) ≡ mark h) → Empty
form-loss f ok = apart (chain (sym (ok (both false))) (ok (both true)))

mark-loss : (g : Bool → Bool) → (∀ h → g (mark h) ≡ allows h true) → Empty
mark-loss g ok = apart (chain (sym (ok (only false))) (ok (both false)))

-- A single structured code can preserve both answers.
pack : Entry → Pair
pack (only a) = pair false a
pack (both a) = pair true a

unpack : Pair → Entry
unpack (pair false a) = only a
unpack (pair true a) = both a

roundtrip : ∀ h → unpack (pack h) ≡ h
roundtrip (only a) = refl
roundtrip (both a) = refl

relabel : Entry → Entry
relabel (only a) = only (flip a)
relabel (both a) = both (flip a)

transport : Pair → Pair
transport (pair b a) = pair b (flip a)

natural-pack : ∀ h → pack (relabel h) ≡ transport (pack h)
natural-pack (only a) = refl
natural-pack (both a) = refl

-- Cheapest local completions can conflict. Their irrevocable records
-- concern the same slot and must be preserved literally by a common log.
price : Bool → Bool → Bool
price false x = x
price true x = flip x

cheap-left : price false false ≡ false
cheap-left = refl

cheap-right : price true true ≡ false
cheap-right = refl

no-merge : ∀ x → x ≡ false → x ≡ true → Empty
no-merge x l r = apart (chain (sym l) r)

-- A symmetry fixing the input must also fix an equivariantly chosen output.
stabilizer : ∀ {X Y : Set} (s : X → X) (t : Y → Y) (f : X → Y) →
             (∀ x → f (s x) ≡ t (f x)) → ∀ x → s x ≡ x → f x ≡ t (f x)
stabilizer s t f eq x same = chain (sym (cong f same)) (eq x)

data Offer : Set where
  tie : Offer
  favored : Bool → Offer

swap : Offer → Offer
swap tie = tie
swap (favored x) = favored (flip x)

no-total : (f : Offer → Bool) → (∀ x → f (swap x) ≡ flip (f x)) → Empty
no-total f eq = fixed (f tie) (stabilizer swap flip f eq tie refl)

-- Supplying an oriented input changes the domain.
choose : Bool → Bool
choose x = x

oriented : ∀ x → choose (flip x) ≡ flip (choose x)
oriented x = refl

-- Actualization need not follow from passing an eligibility check.
data Decision : Set where
  pending : Decision
  commit : Bool → Decision

valid : Pair → Decision → Bool
valid e pending = true
valid e (commit false) = Pair.left e
valid e (commit true) = Pair.right e

open-valid : ∀ d → valid (pair true true) d ≡ true
open-valid pending = refl
open-valid (commit false) = refl
open-valid (commit true) = refl

no-unlicensed : ∀ a → valid (pair false false) (commit a) ≡ false
no-unlicensed false = refl
no-unlicensed true = refl

-- Eligibility is independent if allowed to vary at the SAME support and mark.
-- Both registers below have X = {0,1}, a = 0 and 0 eligible.
record Enriched : Set where
  constructor extend
  field otherEligible : Bool

forget : Enriched → Entry
forget h = both false

no-eligible-decoder : (f : Entry → Bool) →
  (∀ h → f (forget h) ≡ Enriched.otherEligible h) → Empty
no-eligible-decoder f ok =
  apart (chain (sym (ok (extend false))) (ok (extend true)))

-- Binary indicator reduction in the accompanying note leaves exactly
-- four nontrivial event types, in order of the following signatures:
-- hits X only, hits E but misses a, contains a but misses part of E,
-- covers E but misses part of X. Normalization fixes both endpoints.
data Rise : Bool → Bool → Set where
  low : ∀ {b} → Rise false b
  high : Rise true true

data Question : Set where
  couldX couldE did mustE mustX : Question

data Table : Question → Bool → Bool → Bool → Bool → Set where
  cx : Table couldX true  true  true  true
  ce : Table couldE false true  true  true
  da : Table did    false false true  true
  me : Table mustE  false false false true
  mx : Table mustX  false false false false

record Classified (a b c d : Bool) : Set where
  constructor witness
  field
    kind : Question
    evidence : Table kind a b c d

threshold : ∀ a b c d → Rise a b → Rise b c → Rise c d → Classified a b c d
threshold true .true .true .true high high high = witness couldX cx
threshold false true .true .true low high high = witness couldE ce
threshold false false true .true low low high = witness did da
threshold false false false true low low low = witness mustE me
threshold false false false false low low low = witness mustX mx
