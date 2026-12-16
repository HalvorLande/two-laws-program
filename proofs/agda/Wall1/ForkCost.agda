{-# OPTIONS --safe --without-K #-}

module Wall1.ForkCost where

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Agda.Builtin.List as L using (List)
open import LawV2.GenericSubstitutionNaturality using (cong; cong₂; trans; sym)
open import LawV2.SelfContainmentGenerativity using (Fin; Injective; _≤_)
open import Wall1.ForkView
open import Wall1.ForkRadix

private variable
  n k : Nat
  r : Profile
  i j : Level

-- A single position. A test for every tag has one fixed first
-- observation, and the *second* observation identifies that tag.
record Row (r : Profile) (i j : Level) (b : Base) : Set where
  constructor row
  field
    save : Digit r → Tag b
    answer : Digit r → Tag b → Digit r
    law : ∀ d → answer (mask i d) (save d) ≡ mask j d
    test : Tag b → Digit r
    fixed : ∀ a → mask i (test a) ≡ mask i move
    recover-tag : ∀ a → save (mask j (test a)) ≡ a
open Row

width : Profile → Level → Level → Base
width _ blind blind = one
width _ blind split = two
width direct blind full = three
width wrapped blind full = two
width _ split blind = one
width _ split split = one
width direct split full = two
width wrapped split full = one
width _ full _ = one

private
  free-row : (r : Profile) (i j : Level) →
             (∀ (d : Digit r) → mask j (mask i d) ≡ mask j d) → Row r i j one
  free-row r i j h = row (λ _ → only) (λ d _ → mask j d) h
                         (λ _ → move) (λ _ → refl) (λ { only → refl })

  bit : Digit r → Tag two
  bit raw = lo
  bit move = lo
  bit hold = hi

  digit : Tag two → Digit r
  digit lo = move
  digit hi = hold

  bit-law : ∀ (d : Digit r) → digit (bit d) ≡ mask split d
  bit-law raw = refl
  bit-law move = refl
  bit-law hold = refl

  trit : Digit direct → Tag three
  trit raw = first
  trit move = second
  trit hold = third

  td : Tag three → Digit direct
  td first = raw
  td second = move
  td third = hold

  -- The binary tag resolves raw versus move only when demanded.
  flag : Digit direct → Tag two
  flag raw = lo
  flag _ = hi

  read-flag : Digit direct → Tag two → Digit direct
  read-flag hold _ = hold
  read-flag _ lo = raw
  read-flag _ hi = move

table : (r : Profile) (i j : Level) → Row r i j (width r i j)
table direct blind full = row trit (λ _ → td)
  (λ { raw → refl ; move → refl ; hold → refl }) td (λ _ → refl)
  (λ { first → refl ; second → refl ; third → refl })
table direct split full = row flag read-flag
  (λ { raw → refl ; move → refl ; hold → refl })
  (λ { lo → raw ; hi → move }) (λ { lo → refl ; hi → refl })
  (λ { lo → refl ; hi → refl })
table wrapped blind full = row bit (λ _ → digit)
  (λ { move → refl ; hold → refl }) digit (λ _ → refl)
  (λ { lo → refl ; hi → refl })
table r blind split = row bit (λ _ → digit) bit-law digit (λ _ → refl)
  (λ { lo → refl ; hi → refl })
table wrapped split full = free-row _ _ _ (λ { move → refl ; hold → refl })
table r split split = free-row _ _ _ (mask-meet split split)
table r blind blind = free-row _ _ _ (λ _ → refl)
table r split blind = free-row _ _ _ (λ _ → refl)
table r full j = free-row _ _ _ (λ _ → refl)

bases : Profile → Plan n → Plan n → List Base
bases r nil nil = L.[]
bases r (i ∷ᵖ s) (j ∷ᵖ t) = width r i j L.∷ bases r s t

cost : Profile → Plan n → Plan n → Nat
cost r s t = count (bases r s t)

store : (s t : Plan n) → Word r n → Record (bases r s t)
store nil nil [] = end
store {r = r} (i ∷ᵖ s) (j ∷ᵖ t) (d ∷ w) = save (table r i j) d ∷ʳ store s t w

reply : (s t : Plan n) → Word r n → Record (bases r s t) → Word r n
reply nil nil [] end = []
reply {r = r} (i ∷ᵖ s) (j ∷ᵖ t) (d ∷ w) (a ∷ʳ z) =
  answer (table r i j) d a ∷ reply s t w z

correct : (s t : Plan n) (w : Word r n) → reply s t (see s w) (store s t w) ≡ see t w
correct nil nil [] = refl
correct {r = r} (i ∷ᵖ s) (j ∷ᵖ t) (d ∷ w) =
  cong₂ _∷_ (law (table r i j) d) (correct s t w)

send : (s t : Plan n) → Word r n → Fin (cost r s t)
send s t w = pack (store s t w)

decode-with : (s t : Plan n) → Word r n → Fin (cost r s t) → Word r n
decode-with {r = r} s t x k = reply s t x (unpack (bases r s t) k)

upper : (s t : Plan n) (w : Word r n) → decode-with s t (see s w) (send s t w) ≡ see t w
upper s t w rewrite roundtrip (store s t w) = correct s t w

sample : (r : Profile) (s t : Plan n) → Record (bases r s t) → Word r n
sample r nil nil end = []
sample r (i ∷ᵖ s) (j ∷ᵖ t) (a ∷ʳ z) = test (table r i j) a ∷ sample r s t z

blank : (r : Profile) (n : Nat) → Word r n
blank r zero = []
blank r (suc n) = move ∷ blank r n

constant : (r : Profile) (s t : Plan n) (z : Record (bases r s t)) →
           see s (sample r s t z) ≡ see s (blank r n)
constant r nil nil end = refl
constant r (i ∷ᵖ s) (j ∷ᵖ t) (a ∷ʳ z) =
  cong₂ _∷_ (fixed (table r i j) a) (constant r s t z)

recover-all : (r : Profile) (s t : Plan n) (z : Record (bases r s t)) →
              store s t (see t (sample r s t z)) ≡ z
recover-all r nil nil end = refl
recover-all r (i ∷ᵖ s) (j ∷ᵖ t) (a ∷ʳ z) =
  cong₂ _∷ʳ_ (recover-tag (table r i j) a) (recover-all r s t z)

-- Kernel implication is enough for the lower bound. It allows
-- arbitrary joint coding of all coordinates.
Separates : (s t : Plan n) → (Word r n → Fin k) → Set
Separates s t f = ∀ x y → see s x ≡ see s y → f x ≡ f y → see t x ≡ see t y

least : (s t : Plan n) (f : Word r n → Fin k) → Separates s t f → cost r s t ≤ k
least {r = r} s t f h = lower-bound (bases r s t) (λ a → f (sample r s t a)) inj
  where
  inj : Injective (λ z → f (sample r s t z))
  inj {a} {b} e = trans (sym (recover-all r s t a))
    (trans (cong (store s t) (h _ _ (trans (constant r s t a) (sym (constant r s t b))) e))
           (recover-all r s t b))
