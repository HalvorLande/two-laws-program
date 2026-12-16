{-# OPTIONS --safe --without-K #-}

module Wall1.OpenNormalization where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero)
open import LawV2.SelfContainmentGenerativity using (Fin; sym; trans; cong)

-- The homogeneous, constant-motive Unit grammar. The raw term R a x
-- has only constructor beta, with congruence. No eta, equality reflection
-- or claim about other kernel conversions is built into this calculus.
data Term (n : Nat) : Set where
  star z : Term n
  R : Term n → Term n → Term n
  ask : Fin n → Term n → Term n → Term n

infix 4 _≈_
data _≈_ {n} : Term n → Term n → Set where
  beta : ∀ a → R a star ≈ a
  same : ∀ {t} → t ≈ t
  back : ∀ {a b} → a ≈ b → b ≈ a
  join : ∀ {a b c} → a ≈ b → b ≈ c → a ≈ c
  under : ∀ {a b x y} → a ≈ b → x ≈ y → R a x ≈ R b y
  inside : ∀ i {a b x y} → a ≈ b → x ≈ y → ask i a x ≈ ask i b y

contract : ∀ {n} → Term n → Term n → Term n
contract a star = a
contract a z = R a z
contract a (R b t) = R a (R b t)
contract a (ask i p q) = R a (ask i p q)

nf : ∀ {n} → Term n → Term n
nf star = star
nf z = z
nf (R a t) = contract (nf a) (nf t)
nf (ask i p q) = ask i (nf p) (nf q)

sound : ∀ {n} {x y : Term n} → x ≈ y → nf x ≡ nf y
sound (beta a) = refl
sound same = refl
sound (back p) = sym (sound p)
sound (join p q) = trans (sound p) (sound q)
sound (under p q) rewrite sound p | sound q = refl
sound (inside i p q) rewrite sound p | sound q = refl

step : ∀ {n} (a t : Term n) → R a t ≈ contract a t
step a star = beta a
step a z = same
step a (R b t) = same
step a (ask i p q) = same

reduces : ∀ {n} (x : Term n) → x ≈ nf x
reduces star = same
reduces z = same
reduces (R a t) = join (under (reduces a) (reduces t)) (step (nf a) (nf t))
reduces (ask i p q) = inside i (reduces p) (reduces q)

identical : ∀ {n} {a b : Term n} → a ≡ b → a ≈ b
identical refl = same

complete : ∀ {n} (x y : Term n) → nf x ≡ nf y → x ≈ y
complete x y eq = join (reduces x) (join (identical eq) (back (reduces y)))

idempotent : ∀ {n} (x : Term n) → nf (nf x) ≡ nf x
idempotent x = sym (sound (reduces x))

-- Binary bodies have two formal parameters in addition to the target
-- language. A parameter may occur any number of times, including zero.
data Body (n : Nat) : Set where
  first second point neutral : Body n
  rec : Body n → Body n → Body n
  call : Fin n → Body n → Body n → Body n

apply : ∀ {n} → Body n → Term n → Term n → Term n
apply first x y = x
apply second x y = y
apply point x y = star
apply neutral x y = z
apply (rec b t) x y = R (apply b x y) (apply t x y)
apply (call i p q) x y = ask i (apply p x y) (apply q x y)

record Sub (m n : Nat) : Set where
  constructor images
  field
    image : Term n
    body : Fin m → Body n
open Sub public

sub : ∀ {m n} → Sub m n → Term m → Term n
sub σ star = star
sub σ z = image σ
sub σ (R a t) = R (sub σ a) (sub σ t)
sub σ (ask i p q) = apply (body σ i) (sub σ p) (sub σ q)

identity : ∀ {n} → Sub n n
identity = images z (λ i → call i first second)

unchanged : ∀ {n} (t : Term n) → sub identity t ≡ t
unchanged star = refl
unchanged z = refl
unchanged (R a t) rewrite unchanged a | unchanged t = refl
unchanged (ask i p q) rewrite unchanged p | unchanged q = refl

-- A binder-free simultaneous substitution composes literally. When
-- entering a selector body we leave its two formal parameters alone.
embed : ∀ {n} → Term n → Body n
embed star = point
embed z = neutral
embed (R a t) = rec (embed a) (embed t)
embed (ask i p q) = call i (embed p) (embed q)

embedded : ∀ {n} (t x y : Term n) → apply (embed t) x y ≡ t
embedded star x y = refl
embedded z x y = refl
embedded (R a t) x y rewrite embedded a x y | embedded t x y = refl
embedded (ask i p q) x y rewrite embedded p x y | embedded q x y = refl

fill : ∀ {n} → Body n → Body n → Body n → Body n
fill first p q = p
fill second p q = q
fill point p q = point
fill neutral p q = neutral
fill (rec a t) p q = rec (fill a p q) (fill t p q)
fill (call i l r) p q = call i (fill l p q) (fill r p q)

filled : ∀ {n} (b p q : Body n) x y →
         apply (fill b p q) x y ≡ apply b (apply p x y) (apply q x y)
filled first p q x y = refl
filled second p q x y = refl
filled point p q x y = refl
filled neutral p q x y = refl
filled (rec a t) p q x y rewrite filled a p q x y | filled t p q x y = refl
filled (call i l r) p q x y rewrite filled l p q x y | filled r p q x y = refl

replace : ∀ {m n} → Sub m n → Body m → Body n
replace σ first = first
replace σ second = second
replace σ point = point
replace σ neutral = embed (image σ)
replace σ (rec a t) = rec (replace σ a) (replace σ t)
replace σ (call i l r) = fill (body σ i) (replace σ l) (replace σ r)

applied : ∀ {m n} (σ : Sub m n) b x y →
          sub σ (apply b x y) ≡ apply (replace σ b) (sub σ x) (sub σ y)
applied σ first x y = refl
applied σ second x y = refl
applied σ point x y = refl
applied σ neutral x y = sym (embedded (image σ) (sub σ x) (sub σ y))
applied σ (rec a t) x y rewrite applied σ a x y | applied σ t x y = refl
applied σ (call i l r) x y
  rewrite filled (body σ i) (replace σ l) (replace σ r) (sub σ x) (sub σ y)
        | applied σ l x y | applied σ r x y = refl

compose : ∀ {m n k} → Sub m n → Sub n k → Sub m k
compose σ τ = images (sub τ (image σ)) (λ i → replace τ (body σ i))

composes : ∀ {m n k} (σ : Sub m n) (τ : Sub n k) t →
           sub τ (sub σ t) ≡ sub (compose σ τ) t
composes σ τ star = refl
composes σ τ z = refl
composes σ τ (R a t) rewrite composes σ τ a | composes σ τ t = refl
composes σ τ (ask i p q)
  rewrite applied τ (body σ i) (sub σ p) (sub σ q)
        | composes σ τ p | composes σ τ q = refl

-- Conversion is stable under arbitrary body applications and cuts.
respects : ∀ {n} (b : Body n) {a a′ t t′} →
           a ≈ a′ → t ≈ t′ → apply b a t ≈ apply b a′ t′
respects first p q = p
respects second p q = q
respects point p q = same
respects neutral p q = same
respects (rec a t) p q = under (respects a p q) (respects t p q)
respects (call i l r) p q = inside i (respects l p q) (respects r p q)

along : ∀ {m n} (σ : Sub m n) {p q} → p ≈ q → sub σ p ≈ sub σ q
along σ (beta a) = beta (sub σ a)
along σ same = same
along σ (back e) = back (along σ e)
along σ (join e f) = join (along σ e) (along σ f)
along σ (under e f) = under (along σ e) (along σ f)
along σ (inside i e f) = respects (body σ i) (along σ e) (along σ f)

stable : ∀ {m n} (σ : Sub m n) t → nf (sub σ t) ≡ nf (sub σ (nf t))
stable σ t = sound (along σ (reduces t))

-- Re-normalization on the right matters. The open term R z z is
-- normal, but replacing z by star exposes a fresh constructor step.
close : Sub zero zero
close = images star (λ ())

exposed : sub close (nf (R z z)) ≡ R star star
exposed = refl

contracted : nf (sub close (R z z)) ≡ star
contracted = refl

-- Images may also be normalized before they are installed. Only a
-- literal point contracts a body, never a formal parameter.
private
  body-step : ∀ {n} → Body n → Body n → Body n
  body-step a point = a
  body-step a t = rec a t

  body-law : ∀ {n} (a t : Body n) x y →
             R (apply a x y) (apply t x y) ≈ apply (body-step a t) x y
  body-law a point x y = beta (apply a x y)
  body-law a first x y = same
  body-law a second x y = same
  body-law a neutral x y = same
  body-law a (rec b t) x y = same
  body-law a (call i l r) x y = same

body-nf : ∀ {n} → Body n → Body n
body-nf first = first
body-nf second = second
body-nf point = point
body-nf neutral = neutral
body-nf (rec a t) = body-step (body-nf a) (body-nf t)
body-nf (call i p q) = call i (body-nf p) (body-nf q)

body-reduces : ∀ {n} (b : Body n) x y → apply b x y ≈ apply (body-nf b) x y
body-reduces first x y = same
body-reduces second x y = same
body-reduces point x y = same
body-reduces neutral x y = same
body-reduces (rec a t) x y =
  join (under (body-reduces a x y) (body-reduces t x y))
       (body-law (body-nf a) (body-nf t) x y)
body-reduces (call i p q) x y = inside i (body-reduces p x y) (body-reduces q x y)

normalize : ∀ {m n} → Sub m n → Sub m n
normalize σ = images (nf (image σ)) (λ i → body-nf (body σ i))

images-reduce : ∀ {m n} (σ : Sub m n) t → sub σ t ≈ sub (normalize σ) t
images-reduce σ star = same
images-reduce σ z = reduces (image σ)
images-reduce σ (R a t) = under (images-reduce σ a) (images-reduce σ t)
images-reduce σ (ask i p q) =
  join (body-reduces (body σ i) (sub σ p) (sub σ q))
       (respects (body-nf (body σ i)) (images-reduce σ p) (images-reduce σ q))

-- Each delivery can return a normal form for later use. The number of
-- remaining selector premises can increase, decrease or stay constant.
cut : ∀ {m n} → Sub m n → Term m → Term n
cut σ t = nf (sub (normalize σ) t)

one-step : ∀ {m n} (σ : Sub m n) t → cut σ (nf t) ≡ nf (sub σ t)
one-step σ t = sym (trans (stable σ t) (sound (images-reduce σ (nf t))))

data Chain : Nat → Nat → Set where
  done : ∀ {n} → Chain n n
  next : ∀ {n m k} → Sub n m → Chain m k → Chain n k

flatten : ∀ {n m} → Chain n m → Sub n m
flatten done = identity
flatten (next σ cs) = compose σ (flatten cs)

resume : ∀ {n m} → Chain n m → Term n → Term m
resume done t = t
resume (next σ cs) t = resume cs (cut σ t)

replay : ∀ {n m} (cs : Chain n m) t → resume cs (nf t) ≡ nf (sub (flatten cs) t)
replay done t = sym (cong nf (unchanged t))
replay (next σ cs) t rewrite one-step σ t =
  trans (replay cs (sub σ t)) (cong nf (composes σ (flatten cs) t))

-- Equality of normal forms is the exact observable quotient when the
-- generic open result is among the permitted requests. Tests that
-- require elimination of all selectors are a different contract.
Everywhere : ∀ {n} → Term n → Term n → Set
Everywhere {n} p q = ∀ {m} (σ : Sub n m) → sub σ p ≈ sub σ q

sufficient : ∀ {n} (p q : Term n) → nf p ≡ nf q → Everywhere p q
sufficient p q eq σ = along σ (complete p q eq)

necessary : ∀ {n} (p q : Term n) → Everywhere p q → nf p ≡ nf q
necessary p q h = sound (join (back (identical (unchanged p)))
                        (join (h identity) (identical (unchanged q))))

-- A competing store need only return a representative interchangeable
-- with the generic constructor answer. No transition structure, public
-- normalization procedure or decidable test is assumed of that store.
module Minimal {n} {C : Set} (save : Term n → C) (reply : C → Term n)
               (law : ∀ t → reply (save t) ≈ R t star) where
  recover : C → Term n
  recover c = nf (reply c)

  retract : ∀ t → recover (save t) ≡ nf t
  retract t = sound (law t)

  separates : ∀ p q → save p ≡ save q → nf p ≡ nf q
  separates p q e = trans (sym (retract p)) (trans (cong recover e) (retract q))

  all-cuts : ∀ {m} (cs : Chain n m) t →
             resume cs (recover (save t)) ≡ nf (sub (flatten cs) t)
  all-cuts cs t rewrite retract t = replay cs t

-- The bound is attained. Storing just nf t answers the constructor
-- query and every finite chain without retaining a pre-reduction tree.
generic : ∀ {n} (t : Term n) → nf t ≈ R t star
generic t = back (join (beta t) (reduces t))
