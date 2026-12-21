{-# OPTIONS --safe --without-K #-}

-- A30. Exact identification by adaptive point queries, and the distinction
-- between an absence of reads and independence of the returned value.
module RecordGeometry.ProbeIsolation where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.List using (List; []; _∷_)

data Empty : Set where

_≢_ : ∀ {A : Set} → A → A → Set
a ≢ b = (a ≡ b) → Empty
infix 4 _≢_

sym : ∀ {A : Set} {a b : A} → a ≡ b → b ≡ a
sym refl = refl

chain : ∀ {A : Set} {a b c : A} → a ≡ b → b ≡ c → a ≡ c
chain refl e = e

cong : ∀ {A B : Set} (f : A → B) {a b : A} → a ≡ b → f a ≡ f b
cong f refl = refl

module Probe (X : Set) where
  Op : Set
  Op = X → X

  ident : Op
  ident x = x

  -- A leaf can use any representation whose decoded result is a function.
  data Tree : Set where
    done : Op → Tree
    ask  : X → (X → Tree) → Tree

  run : Tree → Op → Op
  run (done answer) f = answer
  run (ask x next) f = run (next (f x)) f

  -- Only the answers along the identity branch need be constrained.
  data Miss (a b : X) : Tree → Set where
    end : ∀ {r} → Miss a b (done r)
    skip : ∀ {x next} → x ≢ a → x ≢ b → Miss a b (next x) →
           Miss a b (ask x next)

  record Swap (a b : X) (f : Op) : Set where
    field
      distinct : a ≢ b
      left : f a ≡ b
      right : f b ≡ a
      other : ∀ x → x ≢ a → x ≢ b → f x ≡ x

  same-leaf : ∀ {a b f t} → Swap a b f → Miss a b t →
              ∀ x → run t ident x ≡ run t f x
  same-leaf sw end x = refl
  same-leaf sw (skip {y} ya yb rest) x
    rewrite Swap.other sw y ya yb = same-leaf sw rest x

  Exact : Tree → Op → Set
  Exact t f = ∀ x → run t f x ≡ f x

  two-missed-impossible : ∀ {a b f t} → Swap a b f → Miss a b t →
                         Exact t ident → Exact t f → Empty
  two-missed-impossible {a} sw miss good-id good-swap =
    Swap.distinct sw (chain (sym (good-id a))
      (chain (same-leaf sw miss a) (chain (good-swap a) (Swap.left sw))))

-- A straight-line Boolean machine. All raw words terminate for total calls.
-- 0 invokes the supplied callback. 1 reads a fixed ambient bit and XORs it
-- into the register. Observing the read event is independent of its value.
Word : Set
Word = List Bool

Op : Set
Op = Bool → Bool

neg : Op
neg false = true
neg true = false

toggle : Bool → Op
toggle false x = x
toggle true x = neg x

eval : Word → Bool → Op → Bool → Bool
eval [] h f x = x
eval (false ∷ w) h f x = eval w h f (f x)
eval (true ∷ w) h f x = eval w h f (toggle h x)

allow : Word → Bool
allow [] = true
allow (false ∷ w) = allow w
allow (true ∷ w) = false

data Reads : Word → Set where
  now : ∀ {w} → Reads (true ∷ w)
  later : ∀ {w} → Reads w → Reads (false ∷ w)

no-read : ∀ {w} → allow w ≡ true → Reads w → Empty
no-read () now
no-read ok (later e) = no-read ok e

complete : ∀ w → (Reads w → Empty) → allow w ≡ true
complete [] absent = refl
complete (false ∷ w) absent = complete w (λ e → absent (later e))
complete (true ∷ w) absent with absent now
... | ()

-- Arbitrary commuting callbacks and any two ambient bits. Covers
-- extensionality (identity transport) and change of coordinates.
uniform : ∀ w → allow w ≡ true → ∀ (p f g : Op) →
          (∀ x → g (p x) ≡ p (f x)) →
          ∀ h k x → eval w k g (p x) ≡ p (eval w h f x)
uniform [] ok p f g commute h k x = refl
uniform (false ∷ w) ok p f g commute h k x
  rewrite commute x = uniform w ok p f g commute h k (f x)
uniform (true ∷ w) () p f g commute h k x

twice : Word
twice = true ∷ true ∷ []

actually-reads : Reads twice
actually-reads = now

cancels : ∀ h f x → eval twice h f x ≡ x
cancels false f x = refl
cancels true f false = refl
cancels true f true = refl

-- Even a client that never reads syntax or frame can contain a local
-- constant which is not preserved by coordinate changes.
constant : Op → Op
constant f x = false

constant-not-natural : ∀ f g → constant g (neg false) ≢ neg (constant f false)
constant-not-natural f g ()


-- Exact semantic preflight. The difference between the two registers is
-- preserved by a Boolean permutation and reset by a constant callback.
slope : Op → Bool
slope f = toggle (f false) (f true)

keep : Bool → Op
keep false d = false
keep true d = d

propagate : ∀ f d x → f (toggle d x) ≡ toggle (keep (slope f) d) (f x)
propagate f false x with slope f
... | false = refl
... | true = refl
propagate f true false with f false | f true
... | false | false = refl
... | false | true = refl
... | true | false = refl
... | true | true = refl
propagate f true true with f false | f true
... | false | false = refl
... | false | true = refl
... | true | false = refl
... | true | true = refl

flip-diff : ∀ d x → neg (toggle d x) ≡ toggle (neg d) x
flip-diff false x = refl
flip-diff true false = refl
flip-diff true true = refl

delta : Word → Bool → Bool → Bool
delta [] s d = d
delta (false ∷ w) s d = delta w s (keep s d)
delta (true ∷ w) s d = delta w s (neg d)

track : ∀ w f d x → eval w true f (toggle d x) ≡
        toggle (delta w (slope f) d) (eval w false f x)
track [] f d x = refl
track (false ∷ w) f d x rewrite propagate f d x =
  track w f (keep (slope f) d) (f x)
track (true ∷ w) f d x rewrite flip-diff d x = track w f (neg d) x

Private : Word → Set
Private w = ∀ f x → eval w true f x ≡ eval w false f x

-- The first flag counts all reads modulo two, the second counts only
-- reads after the last call. Both must be zero.
check : Word → Bool
check w with delta w true false | delta w false false
... | false | false = true
... | _ | _ = false

passed : ∀ w → check w ≡ true → ∀ s → delta w s false ≡ false
passed w ok true with delta w true false | delta w false false
passed w ok true | false | false = refl
passed w () true | false | true
passed w () true | true | _
passed w ok false with delta w true false | delta w false false
passed w ok false | false | false = refl
passed w () false | false | true
passed w () false | true | _

check-sound : ∀ w → check w ≡ true → Private w
check-sound w ok f x = chain (track w f false x)
  (cong (λ d → toggle d (eval w false f x)) (passed w ok (slope f)))

unchanged : ∀ d x → toggle d x ≡ x → d ≡ false
unchanged false x e = refl
unchanged true false ()
unchanged true true ()

necessary : ∀ w → Private w → ∀ f → delta w (slope f) false ≡ false
necessary w good f = unchanged _ (eval w false f false)
  (chain (sym (track w f false false)) (good f false))

check-complete : ∀ w → Private w → check w ≡ true
check-complete w good
  rewrite necessary w good (λ x → x) | necessary w good (λ _ → false) = refl
