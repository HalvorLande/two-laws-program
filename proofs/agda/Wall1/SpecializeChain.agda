{-# OPTIONS --safe --without-K #-}

module Wall1.SpecializeChain where

-- An ordered list of outer Unit instances separated by arbitrary stock
-- conversion. This is the structural layer. Admission of the particular
-- instances and permission to cut are separate checks (SpecializeReplay).
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc; _-_; _+_)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.GenericSubstitutionNaturality
open import Wall1.SpecializeDiamond
open import Wall1.SpecializeMaps
import Wall1.ConsumerReplay as R
import Wall1.ConsumerSyntax as K
import Wall1.SealedSubstitution as S
module U = S.UnitRule 0

private variable
  V W Z : Set
  a b c d p q : KTm V
  n : Nat

record Atom (V : Set) : Set where
  constructor atom
  field
    motive base : KTm V
open Atom public

redex : KTm V → KTm V → KTm V
redex p m = K.use p m k-unit

claim : Atom V → EqContract V
claim (atom p m) = U.beta p m

source : Atom V → KTm V
source (atom p m) = redex p m

send : Sub V W → Atom V → Atom W
send σ (atom p m) = atom (subst σ p) (subst σ m)

literal : (σ : Sub V W) (x : Atom V) → subst-eq σ (claim x) ≡ claim (send σ x)
literal σ x = refl

twice : (τ : Sub W Z) (σ : Sub V W) (x : Atom V) →
        send τ (send σ x) ≡ send (τ ∘s σ) x
twice τ σ (atom p m) = cong₂ atom (subst-comp τ σ p) (subst-comp τ σ m)

private variable
  x y : Atom V
  xs ys zs : List (Atom V)

data Trace {V : Set} (a : KTm V) : List (Atom V) → KTm V → Set where
  end : ∀ {b} → a ≈ b → Trace a [] b
  link : ∀ {x xs b} → a ≈ source x → Trace (base x) xs b → Trace a (x ∷ xs) b

change : a ≈ b → Trace b xs c → Trace a xs c
change h (end e) = end (via h e)
change h (link e t) = link (via h e) t

infixr 5 _++_
_++_ : {A : Set} → List A → List A → List A
[] ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

cut : Trace a xs b → Trace b ys c → Trace a (xs ++ ys) c
cut (end e) u = change e u
cut (link e t) u = link e (cut t u)

push : (σ : Sub V W) {a b : KTm V} {xs : List (Atom V)} → Trace a xs b →
       Trace (subst σ a) (map-list (send σ) xs) (subst σ b)
push σ (end e) = end (move σ e)
push σ (link e t) = link (move σ e) (push σ t)

-- Recover the normalized parameters from a normal representative of
-- the left side. No reduction can change or consume the opaque head.
data Exposes {V : Set} (p b : KTm V) : KTm V → Set where
  expose : ∀ {q c} → p ↠ q → b ↠ c → Exposes p b (redex q c)

unpack : redex p b ↠ c → Exposes p b c
unpack stop = expose stop stop
unpack (step (app (app (app glob u) v) star) rest) with unpack rest
... | expose us vs = expose (step u us) (step v vs)

peel : Normal a → a ≈ redex p b → Exposes p b a
peel h (meet t s r) with R.stays h (to-stock s)
... | refl = unpack r

normal-call : Normal p → Normal b → Normal (redex p b)
normal-call h k (K.ap₁ (K.ap₁ (K.ap₁ ())))
normal-call h k (K.ap₁ (K.ap₁ (K.ap₂ q))) = h q
normal-call h k (K.ap₁ (K.ap₂ q)) = k q
normal-call h k (K.ap₂ ())

normal-motive : Normal (redex p b) → Normal p
normal-motive h s = h (K.ap₁ (K.ap₁ (K.ap₂ s)))

normal-base : Normal (redex p b) → Normal b
normal-base h s = h (K.ap₁ (K.ap₂ s))

-- The source may already end in more redexes than the requested run.
-- Rank counts only the consecutive outer constructor calls.
depth : KTm V → Nat
depth (k-app (k-app (k-app (k-global zero) p) m) k-unit) = suc (depth m)
depth _ = zero

count : {A : Set} → List A → Nat
count [] = zero
count (_ ∷ xs) = suc (count xs)

data Face {V : Set} : KTm V → Set where
  hit : (p m : KTm V) → Face (redex p m)
  miss : ∀ {a} → Face a

face : (a : KTm V) → Face a
face (k-app (k-app (k-app (k-global zero) p) m) k-unit) = hit p m
face _ = miss

take : Nat → KTm V → List (Atom V)
take zero _ = []
take (suc n) t with face t
... | hit p m = atom p m ∷ take n m
... | miss = []

drop : Nat → KTm V → KTm V
drop zero t = t
drop (suc n) t with face t
... | hit p m = drop n m
... | miss = t

-- The comparison is on individual motive/method images. Rebuilding a
-- conclusion leaves P(*) as an application, as the instance test does.
record Reissue (x y : Atom V) : Set where
  constructor issue
  field
    p-ok : Image (motive x)
    m-ok : Image (base x)
    built : atom (nf p-ok) (nf m-ok) ≡ y
open Reissue public

data Reissues {V : Set} : List (Atom V) → List (Atom V) → Set where
  none : Reissues [] []
  next : ∀ {x y xs ys} → Reissue x y → Reissues xs ys → Reissues (x ∷ xs) (y ∷ ys)

deterministic : Reissue x y → Reissue x (atom p b) → y ≡ atom p b
deterministic (issue i j refl) (issue u v refl) = cong₂ atom (equal same i u) (equal same j v)

unique-list : Reissues xs ys → Reissues xs zs → ys ≡ zs
unique-list none none = refl
unique-list (next e h) (next f k) = cong₂ _∷_ (deterministic e f) (unique-list h k)

-- Decode by length from a single normal input. The other endpoint
-- automatically has a normal representative, even without a normalizer.
record Recovery (a : KTm V) (xs : List (Atom V)) (b : KTm V) : Set where
  constructor found
  field
    packets : Reissues xs (take (count xs) a)
    halt : Normal (drop (count xs) a)
    ends : b ≈ drop (count xs) a
    distance : depth a ≡ count xs + depth (drop (count xs) a)
open Recovery public

read : Normal a → Trace a xs b → Recovery a xs b
read h (end e) = found none h (back e) refl
read h (link {x = atom p m} e u) with peel h e
... | expose hp hm with read (normal-base h) (change (back (forward hm)) u)
...   | found qs last end′ n =
  found (next (issue (image _ (normal-motive h) (forward hp))
                     (image _ (normal-base h) (forward hm)) refl) qs)
        last end′ (cong suc n)

private
  add-suc : ∀ i j → i + suc j ≡ suc (i + j)
  add-suc zero j = refl
  add-suc (suc i) j = cong suc (add-suc i j)

  minus : ∀ n m → (n + m) - m ≡ n
  minus n zero = right-zero n
    where
    right-zero : ∀ i → i + zero ≡ i
    right-zero zero = refl
    right-zero (suc i) = cong suc (right-zero i)
  minus n (suc m) rewrite add-suc n m = minus n m

length : (i : Image a) (j : Image b) → Trace a xs b → depth (nf i) - depth (nf j) ≡ count xs
length {xs = xs} i j h with read (normal i) (change (back (correct i)) h)
... | found qs last e n rewrite unique (normal j) last (via (back (correct j)) e) | n = minus (count xs) (depth (drop (count xs) (nf i)))

decode : KTm V → KTm V → List (Atom V)
decode a b = take (depth a - depth b) a

recover : (i : Image a) (j : Image b) → Trace a xs b → Reissues xs (decode (nf i) (nf j))
recover i j h rewrite length i j h = packets (read (normal i) (change (back (correct i)) h))

-- Identical endpoints modulo stock computation force the same list
-- of reissued instances. The supplied histories may have different cuts,
-- intermediate bridges, map factorizations or input spellings.
same-history : (i : Image a) (j : Image b) → a ≈ c → b ≈ d →
               Trace a xs b → Trace c ys d → Reissues xs zs →
               Σ (Reissues ys zs) (λ _ → count xs ≡ count ys)
same-history {xs = xs} {ys = ys} i j l r h k f = transfer (unique-list (recover i j h) f)
  where
  ix = image (nf i) (normal i) (via (back l) (correct i))
  jx = image (nf j) (normal j) (via (back r) (correct j))
  transfer : ∀ {z} → decode (nf i) (nf j) ≡ z → Σ (Reissues ys z) (λ _ → count xs ≡ count ys)
  transfer refl = recover ix jx k , trans (sym (length i j h)) (length ix jx k)
