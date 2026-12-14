{-# OPTIONS --safe --cubical --guardedness #-}

module RecordGeometry.LocalEquilibrium where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; invEq; retEq)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Bool using (Bool; false; true)
open import Cubical.Data.Empty.Base using (⊥)
import Cubical.Data.Empty as Empty
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; _·_; snotz; predℕ)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Relation.Nullary.Base using (Discrete; Dec; yes; no)

-- Word i is the ordered pair of levels (i,3-i). The local state space
-- is the whole shell at total energy 3. Each word stores exactly two bits.
data Word : Type₀ where a b c d : Word

level : Word → ℕ
level a = 0
level b = 1
level c = 2
level d = 3

mirror : Word → Word
mirror a = d
mirror b = c
mirror c = b
mirror d = a

shell : ∀ x → level x + level (mirror x) ≡ 3
shell a = refl
shell b = refl
shell c = refl
shell d = refl

Bits = Bool × Bool

encode : Bits → Word
encode (false , false) = a
encode (false , true) = b
encode (true , false) = c
encode (true , true) = d

decode : Word → Bits
decode a = false , false
decode b = false , true
decode c = true , false
decode d = true , true

unpack : ∀ u → decode (encode u) ≡ u
unpack (false , false) = refl
unpack (false , true) = refl
unpack (true , false) = refl
unpack (true , true) = refl

repack : ∀ x → encode (decode x) ≡ x
repack a = refl
repack b = refl
repack c = refl
repack d = refl

-- No distance, probability distribution or scheduler enters these rights.
module Regions {I : Type₀} (dec : Discrete I) where
  State = I → Word

  apply : {A : Type₀} → Dec A → (Word → Word) → Word → Word
  apply (yes _) f w = f w
  apply (no _) f w = w

  edit : I → (Word → Word) → State → State
  edit i f x j = apply (dec j i) f (x j)

  here : ∀ i f x → edit i f x i ≡ f (x i)
  here i f x with dec i i
  ... | yes _ = refl
  ... | no p = Empty.rec (p refl)

  away : ∀ i f x j → (j ≡ i → ⊥) → edit i f x j ≡ x j
  away i f x j neq with dec j i
  ... | yes p = Empty.rec (neq p)
  ... | no _ = refl

  read : I → State → Bits × State
  read i x = decode (x i) , x

  nondestructive : ∀ i x → snd (read i x) ≡ x
  nondestructive i x = refl

  write : I → Bits → State → State
  write i u = edit i (λ _ → encode u)

  deliver : ∀ i u x → fst (read i (write i u x)) ≡ u
  deliver i u x = cong decode (here i (λ _ → encode u) x) ∙ unpack u

  -- Retaining the displaced word in a port makes the write reversible.
  swap : I → Bits × State → Bits × State
  swap i (u , x) = decode (x i) , write i u x

  restore : ∀ i u x → write i (decode (x i)) (write i u x) ≡ x
  restore i u x = funExt at
    where
    at : ∀ j → write i (decode (x i)) (write i u x) j ≡ x j
    at j with dec j i
    ... | yes p = repack (x i) ∙ cong x (sym p)
    ... | no _ = refl

  swap-twice : ∀ i t → swap i (swap i t) ≡ t
  swap-twice i (u , x) = cong₂ _,_ (deliver i u x) (restore i u x)

  commute : ∀ i j → (i ≡ j → ⊥) → ∀ f g x →
            edit i f (edit j g x) ≡ edit j g (edit i f x)
  commute i j neq f g x = funExt at
    where
    at : ∀ k → edit i f (edit j g x) k ≡ edit j g (edit i f x) k
    at k with dec k i | dec k j
    ... | yes p | yes q = Empty.rec (neq (sym p ∙ q))
    ... | yes _ | no _ = refl
    ... | no _ | yes _ = refl
    ... | no _ | no _ = refl

  undo : ∀ i (e : Word ≃ Word) x → edit i (invEq e) (edit i (fst e) x) ≡ x
  undo i e x = funExt at
    where
    at : ∀ j → edit i (invEq e) (edit i (fst e) x) j ≡ x j
    at j with dec j i
    ... | yes _ = retEq e (x j)
    ... | no _ = refl

  conserved : ∀ i f x j → let y = edit i f x j in
    level y + level (mirror y) ≡ level (x j) + level (mirror (x j))
  conserved i f x j = shell (edit i f x j) ∙ sym (shell (x j))

-- Restrict to a subfamily or rename the regions. A targeted operation
-- still has one target because the reindexing is injective.
module Reindex {I J : Type₀} (di : Discrete I) (dj : Discrete J)
               (r : J → I) (inj : ∀ j k → r j ≡ r k → j ≡ k) where
  natural : ∀ i f x → (λ j → Regions.edit di (r i) f x (r j))
                      ≡ Regions.edit dj i f (λ j → x (r j))
  natural i f x = funExt at
    where
    at : ∀ j → Regions.edit di (r i) f x (r j) ≡ Regions.edit dj i f (λ j → x (r j)) j
    at j with di (r j) (r i) | dj j i
    ... | yes _ | yes _ = refl
    ... | yes p | no q = Empty.rec (q (inj j i p))
    ... | no p | yes q = Empty.rec (p (cong r q))
    ... | no _ | no _ = refl

-- Counts on the four words. For a reversible action, this is precisely
-- invariance of the counts under its pushforward.
Counts = Word → ℕ

Full : Counts → Type₀
Full w = ∀ x → w x ≡ 0 → ⊥

-- A standing guarantee must work at every supported word. Allow any
-- implementation, interface and plan cost. If weights affect the test
-- only through support, even the feasible budgets coincide. This does
-- not cover average runtime, noise or a source-dependent repair bill.
module Reservation {Plan : Type₀} (serves : Plan → Word → Type₀)
                   (cost : Plan → ℕ) where
  Fits : Counts → ℕ → Type₀
  Fits w n = Σ[ p ∈ Plan ] ((cost p ≡ n) × (∀ x → (w x ≡ 0 → ⊥) → serves p x))

  transfer : ∀ w v → Full w → ∀ n → Fits w n → Fits v n
  transfer w v full n (p , price , works) = p , price , λ x _ → works x (full x)

  same-budgets : ∀ w v → Full w → Full v → ∀ n →
                 (Fits w n → Fits v n) × (Fits v n → Fits w n)
  same-budgets w v fw fv n = transfer w v fw n , transfer v w fv n

Invariant : Counts → (Word → Word) → Type₀
Invariant w f = ∀ i → w (f i) ≡ w i

Uniform : Counts → Type₀
Uniform w = ∀ i → w i ≡ w a

turn back : Word → Word
turn a = b
turn b = c
turn c = d
turn d = a
back a = d
back b = a
back c = b
back d = c

cycle : Word ≃ Word
cycle = isoToEquiv (iso turn back
  (λ { a → refl ; b → refl ; c → refl ; d → refl })
  (λ { a → refl ; b → refl ; c → refl ; d → refl }))

transitive-action : ∀ w → Invariant w (fst cycle) → Uniform w
transitive-action w p a = refl
transitive-action w p b = p a
transitive-action w p c = p b ∙ p a
transitive-action w p d = p c ∙ p b ∙ p a

all-actions : ∀ w → Uniform w → (e : Word ≃ Word) → Invariant w (fst e)
all-actions w u e x = u (fst e x) ∙ sym (u x)

-- Equal-product tests for an independent pair of identically distributed
-- levels. This is an extra statistical assumption about the ensemble.
-- At positive weights the two last equations say that both remaining
-- successive ratios equal w(b)/w(a). No division is needed to check them.
module Products {V : Type₀} (_⊗_ : V → V → V) (w : Word → V) where
  Balanced : Type₀
  Balanced = ∀ i j k l → level i + level j ≡ level k + level l →
             w i ⊗ w j ≡ w k ⊗ w l

  Geometric : Type₀
  Geometric = ((w a ⊗ w c) ≡ (w b ⊗ w b)) × ((w a ⊗ w d) ≡ (w b ⊗ w c))

  common-ratio : Balanced → Geometric
  common-ratio balance = balance a c b b refl , balance a d b c refl

module Examples where
  symmetric : ℕ → ℕ → Counts
  symmetric m n a = m
  symmetric m n b = n
  symmetric m n c = n
  symmetric m n d = m

  retained : ∀ m n → Invariant (symmetric m n) mirror
  retained m n a = refl
  retained m n b = refl
  retained m n c = refl
  retained m n d = refl

  repeat-swap : ℕ → Word → Word
  repeat-swap zero x = x
  repeat-swap (suc k) x = mirror (repeat-swap k x)

  persistent : ∀ m n k → Invariant (symmetric m n) (repeat-swap k)
  persistent m n zero x = refl
  persistent m n (suc k) x = retained m n (repeat-swap k x) ∙ persistent m n k x

  outer flat inner : Counts
  outer = symmetric 3 1
  flat = symmetric 2 2
  inner = symmetric 1 3

  -- Positive counts, total 8, first-level mean 12/8. The second level
  -- has the same mean since each word lies on the energy-3 shell.
  Matched : Counts → Type₀
  Matched w = Full w ×
    (w a + w b + w c + w d ≡ 8) × (w b + 2 · w c + 3 · w d ≡ 12)

  matched : Matched outer × Matched flat × Matched inner
  matched = (positive 2 0 , refl , refl) , (positive 1 1 , refl , refl) ,
            (positive 0 2 , refl , refl)
    where
    positive : ∀ m n x → symmetric (suc m) (suc n) x ≡ 0 → ⊥
    positive m n a = snotz
    positive m n b = snotz
    positive m n c = snotz
    positive m n d = snotz

  control : (e : Word ≃ Word) → Invariant flat (fst e)
  control = all-actions flat (λ { a → refl ; b → refl ; c → refl ; d → refl })

  private
    unequal : 3 ≡ 1 → ⊥
    unequal p = snotz (cong predℕ p)

  outer-moves : Invariant outer (fst cycle) → ⊥
  outer-moves p = unequal (sym (p a))

  inner-moves : Invariant inner (fst cycle) → ⊥
  inner-moves p = unequal (p a)

  outer-nongeometric : Products.Geometric _·_ outer → ⊥
  outer-nongeometric p = unequal (fst p)

  inner-nongeometric : Products.Geometric _·_ inner → ⊥
  inner-nongeometric p = snotz (cong (λ n → predℕ (predℕ (predℕ n))) (sym (fst p)))

  -- Conditioning a product of single-level weights on energy 3 can
  -- hide non-geometric weights. All four products are 6 in this case.
  hidden : Counts
  hidden a = 1
  hidden b = 2
  hidden c = 3
  hidden d = 6

  shell-uniform : ∀ i → hidden i · hidden (mirror i) ≡ 6
  shell-uniform a = refl
  shell-uniform b = refl
  shell-uniform c = refl
  shell-uniform d = refl

  hidden-nongeometric : Products.Geometric _·_ hidden → ⊥
  hidden-nongeometric p = snotz (cong (λ n → predℕ (predℕ (predℕ n))) (sym (fst p)))
