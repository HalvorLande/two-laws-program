{-# OPTIONS --safe --without-K #-}

-- A reader gives one Boolean answer per event. No subset report or
-- union law is assumed. X contains the possible outcomes at this
-- resolution. A test on a larger label set is first restricted to X.
module SelectionDepth.EventQuestions where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Agda.Builtin.Unit using (⊤; tt)
open import SelectionDepth.RegisterTests
  using (Finite; Test; empty; full; some; Member; here; there)
open Finite

data ⊥ : Set where

private
  sym : {X : Set} {x y : X} → x ≡ y → y ≡ x
  sym refl = refl

  infixr 2 _∙_
  _∙_ : {X : Set} {x y z : X} → x ≡ y → y ≡ z → x ≡ z
  refl ∙ q = q

  cong : {X Y : Set} (f : X → Y) {x y : X} → x ≡ y → f x ≡ f y
  cong f refl = refl

  by-true : {p q : Bool} → (p ≡ true → q ≡ true) →
            (q ≡ true → p ≡ true) → p ≡ q
  by-true {true} f g = sym (f refl)
  by-true {false} {true} f g = g refl
  by-true {false} {false} f g = refl

  absurd : {X : Set} → ⊥ → X
  absurd ()

  clash : false ≡ true → ⊥
  clash ()

Onto : {X Y : Set} → (X → Y) → Set
Onto {X} f = ∀ y → Σ X (λ x → f x ≡ y)

_⊆_ : {X : Set} → Test X → Test X → Set
U ⊆ V = ∀ x → U x ≡ true → V x ≡ true

record Question : Set₁ where
  field
    ask : ∀ {X} → Finite X → X → Test X → Bool
    zero : ∀ {X} (F : Finite X) a → ask F a empty ≡ false
    one  : ∀ {X} (F : Finite X) a → ask F a full ≡ true
    monotone : ∀ {X} (F : Finite X) a U V →
               U ⊆ V → ask F a U ≡ true → ask F a V ≡ true
    pullback : ∀ {X Y} (F : Finite X) (G : Finite Y) (f : X → Y) →
               Onto f → ∀ a V → ask F a (λ x → V (f x)) ≡ ask G (f a) V
open Question

Same : Question → Question → Set₁
Same Q K = ∀ {X} (F : Finite X) a U → ask Q F a U ≡ ask K F a U

private
  ext : ∀ Q {X} (F : Finite X) a U V →
        (∀ x → U x ≡ V x) → ask Q F a U ≡ ask Q F a V
  ext Q F a U V e = by-true
    (monotone Q F a U V (λ x p → sym (e x) ∙ p))
    (monotone Q F a V U (λ x p → e x ∙ p))

  -- Search the enumeration and use coverage to interpret the result.
  hit : ∀ {X} (U : Test X) xs → some xs U ≡ true →
        Σ X (λ x → U x ≡ true)
  hit U (x ∷ xs) e with U x in p
  ... | true  = x , p
  ... | false = hit U xs e

  accept : ∀ {X} (U : Test X) {xs x} →
           Member x xs → U x ≡ true → some xs U ≡ true
  accept U {x = x} here p rewrite p = refl
  accept U {y ∷ xs} (there m) p with U y
  ... | true  = refl
  ... | false = accept U m p

  miss : ∀ {X} (U : Test X) {xs x} →
         Member x xs → some xs U ≡ false → U x ≡ false
  miss U {y ∷ xs} here p with U y
  ... | false = refl
  ... | true  = absurd (clash (sym p))
  miss U {y ∷ xs} (there m) p with U y
  ... | false = miss U m p
  ... | true  = absurd (clash (sym p))

-- All three proposed rules satisfy the laws. Duality reverses both
-- the event and the answer, which preserves monotonicity.
actual : Question
ask actual F a U = U a
zero actual F a = refl
one actual F a = refl
monotone actual F a U V e = e a
pullback actual F G f onto a V = refl

possible : Question
ask possible F a U = some (values F) U
zero possible {X} F a = none (values F)
  where
  none : (xs : List X) → some xs empty ≡ false
  none [] = refl
  none (x ∷ xs) = none xs
one possible F a = accept full (covers F a) refl
monotone possible F a U V e p with hit U (values F) p
... | x , q = accept V (covers F x) (e x q)
pullback possible F G f onto a V = by-true forward backward
  where
  U = λ x → V (f x)
  forward : some (values F) U ≡ true → some (values G) V ≡ true
  forward p with hit U (values F) p
  ... | x , q = accept V (covers G (f x)) q
  backward : some (values G) V ≡ true → some (values F) U ≡ true
  backward p with hit V (values G) p
  ... | y , q with onto y
  ... | x , e = accept U (covers F x) (cong V e ∙ q)

neg : Bool → Bool
neg false = true
neg true = false

complement : ∀ {X} → Test X → Test X
complement U x = neg (U x)

private
  involution : ∀ b → neg (neg b) ≡ b
  involution false = refl
  involution true = refl

  contra : ∀ b c → (b ≡ true → c ≡ true) → neg c ≡ true → neg b ≡ true
  contra false c f p = refl
  contra true false f p = f refl

dual : Question → Question
ask (dual Q) F a U = neg (ask Q F a (complement U))
zero (dual Q) F a = cong neg (one Q F a)
one (dual Q) F a = cong neg (zero Q F a)
monotone (dual Q) F a U V e =
  contra (ask Q F a (complement V)) (ask Q F a (complement U))
    (monotone Q F a (complement V) (complement U)
      (λ x → contra (U x) (V x) (e x)))
pullback (dual Q) F G f onto a V = cong neg (pullback Q F G f onto a (complement V))

necessary : Question
necessary = dual possible

necessity-all : ∀ {X} (F : Finite X) a U →
                ask necessary F a U ≡ true → ∀ x → U x ≡ true
necessity-all F a U p x =
  sym (involution (U x)) ∙ cong neg (miss (complement U) (covers F x)
    (sym (involution (some (values F) (complement U))) ∙ cong neg p))

all-necessity : ∀ {X} (F : Finite X) a U →
                (∀ x → U x ≡ true) → ask necessary F a U ≡ true
all-necessity F a U p = ext necessary F a U full p ∙ one necessary F a

dual-possible : Same (dual possible) necessary
dual-possible F a U = refl

dual-necessary : Same (dual necessary) possible
dual-necessary F a U =
  involution (ask possible F a (complement (complement U))) ∙
  ext possible F a (complement (complement U)) U (λ x → involution (U x))

dual-actual : Same (dual actual) actual
dual-actual F a U = involution (U a)

private
  two : Finite Bool
  values two = false ∷ true ∷ []
  covers two false = here
  covers two true = there here
  atom two false x = neg x
  atom two true x = x
  self two false = refl
  self two true = refl
  exact two false false p = refl
  exact two true  true  p = refl

  data Three : Set where
    l m r : Three

  three : Finite Three
  values three = l ∷ m ∷ r ∷ []
  covers three l = here
  covers three m = there here
  covers three r = there (there here)
  atom three l l = true
  atom three m m = true
  atom three r r = true
  atom three _ _ = false
  self three l = refl
  self three m = refl
  self three r = refl
  exact three l l p = refl
  exact three m m p = refl
  exact three r r p = refl

  id : Bool → Bool
  id b = b

-- Membership of the mark in a proper nonempty event is the only
-- bit left after recoding that event by its characteristic function.
bit : Question → Bool → Bool
bit Q a = ask Q two a id

binary-controls : ∀ Q K → (∀ b → bit Q b ≡ bit K b) → Same Q K
binary-controls Q K e F a U with some (values F) U in p
... | false =
  let all-false = λ x → miss U (covers F x) p
  in ext Q F a U empty all-false ∙ zero Q F a ∙
     sym (ext K F a U empty all-false ∙ zero K F a)
... | true with some (values F) (complement U) in q
...   | false =
  let all-true = λ x → sym (involution (U x)) ∙
                cong neg (miss (complement U) (covers F x) q)
  in ext Q F a U full all-true ∙ one Q F a ∙
     sym (ext K F a U full all-true ∙ one K F a)
...   | true = pullback Q F two U onto a id ∙ e (U a) ∙
               sym (pullback K F two U onto a id)
  where
  onto : Onto U
  onto true = hit U (values F) p
  onto false with hit (complement U) (values F) q
  ... | x , b = x , (sym (involution (U x)) ∙ cong neg b)

-- The events {l} and {l,m} are nested. Both are proper and the
-- latter contains the mark m. This forces bit Q false ≤ bit Q true.
ordered : ∀ Q → bit Q false ≡ true → bit Q true ≡ true
ordered Q p =
  sym (pullback Q three two large onto-large m id) ∙
  monotone Q three m small large subset
    (pullback Q three two small onto-small m id ∙ p)
  where
  small large : Test Three
  small l = true
  small _ = false
  large r = false
  large _ = true
  onto-small : Onto small
  onto-small false = m , refl
  onto-small true  = l , refl
  onto-large : Onto large
  onto-large false = r , refl
  onto-large true  = m , refl
  subset : small ⊆ large
  subset l p = refl

data Canonical (Q : Question) : Set₁ where
  some-point : Same Q possible → Canonical Q
  the-mark   : Same Q actual → Canonical Q
  all-points : Same Q necessary → Canonical Q

exactly-three : ∀ Q → Canonical Q
exactly-three Q with bit Q false in e
... | true = some-point (binary-controls Q possible
               λ { false → e ; true → ordered Q e })
... | false with bit Q true in d
...   | true  = the-mark (binary-controls Q actual
                  λ { false → e ; true → d })
...   | false = all-points (binary-controls Q necessary
                  λ { false → e ; true → d })

-- Respectively the binary answers are 11, 01, 00.
possible-actual : Same possible actual → ⊥
possible-actual same = clash (sym (same two false id))

possible-necessary : Same possible necessary → ⊥
possible-necessary same = clash (sym (same two true id))

actual-necessary : Same actual necessary → ⊥
actual-necessary same = clash (sym (same two true id))

-- Recovery on ambient labels. Only the finite candidate alphabet Ω
-- and the answers to source questions are passed to a decoder. The
-- possible subset is presented by an injection j from a finite X.
Injective : ∀ {X Y : Set} → (X → Y) → Set
Injective j = ∀ x y → j x ≡ j y → x ≡ y

answers : ∀ {Ω X} → Question → Finite X → (X → Ω) → X → Test Ω → Bool
answers Q F j a V = ask Q F a (λ x → V (j x))

record Recovers (Q K : Question) : Set₁ where
  field
    decode : ∀ {Ω} → Finite Ω → (Test Ω → Bool) → Test Ω → Bool
    respects : ∀ {Ω} (G : Finite Ω) u v → (∀ V → u V ≡ v V) →
               ∀ V → decode G u V ≡ decode G v V
    correct : ∀ {Ω X} (G : Finite Ω) (F : Finite X) (j : X → Ω) →
              Injective j → ∀ a V →
              decode G (answers Q F j a) V ≡ answers K F j a V
open Recovers

dual-recovery : ∀ Q K → Same (dual Q) K → Recovers Q K
decode (dual-recovery Q K e) G u V = neg (u (complement V))
respects (dual-recovery Q K e) G u v eq V = cong neg (eq (complement V))
correct (dual-recovery Q K e) G F j inj a V = e F a (λ x → V (j x))

possible-to-necessary : Recovers possible necessary
possible-to-necessary = dual-recovery possible necessary dual-possible

necessary-to-possible : Recovers necessary possible
necessary-to-possible = dual-recovery necessary possible dual-necessary

private
  singleton : Finite ⊤
  values singleton = tt ∷ []
  covers singleton tt = here
  atom singleton tt tt = true
  self singleton tt = refl
  exact singleton tt tt p = refl

  -- Compare any two presentations within the same ambient alphabet.
  transfer : ∀ {Q K} (d : Recovers Q K) {Ω X Y} (G : Finite Ω)
             (F : Finite X) (j : X → Ω) → Injective j → ∀ a →
             (H : Finite Y) (k : Y → Ω) → Injective k → ∀ b →
             (∀ V → answers Q F j a V ≡ answers Q H k b V) →
             ∀ V → answers K F j a V ≡ answers K H k b V
  transfer d G F j inj a H k inc b eq V =
    sym (correct d G F j inj a V) ∙ respects d G _ _ eq V ∙
    correct d G H k inc b V

  same-support : ∀ {Q} → Recovers Q actual →
                 (∀ V → answers Q two id false V ≡ answers Q two id true V) → ⊥
  same-support d eq = clash (transfer d two two id (λ x y p → p) false
                                           two id (λ x y p → p) true eq id)

  same-mark : ∀ {K} → Recovers actual K → ∀ V →
              answers K singleton empty tt V ≡ answers K two id false V
  same-mark d = transfer d two singleton empty (λ _ _ _ → refl) tt
                              two id (λ x y p → p) false (λ _ → refl)

possible-loses-mark : Recovers possible actual → ⊥
possible-loses-mark d = same-support d (λ _ → refl)

necessary-loses-mark : Recovers necessary actual → ⊥
necessary-loses-mark d = same-support d (λ _ → refl)

actual-loses-possible : Recovers actual possible → ⊥
actual-loses-possible d = clash (same-mark d id)

actual-loses-necessary : Recovers actual necessary → ⊥
actual-loses-necessary d = clash (sym (same-mark d neg))
