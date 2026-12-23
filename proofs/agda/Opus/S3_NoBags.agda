{-# OPTIONS --safe --without-K #-}

-- Sprint 3, turn 5. No hiding places.
--
--   same-size       a part of a finite whole that is as large as the whole is the whole
--   nothing-lost    if what can be asked never grows with time, and all moments are alike in
--                   size, then whatever can be asked now can be asked at every later moment
--   hovers          an edge has at least one way of its own, so what hovers near it never has
--                   more than the whole price
--   both-count      if one who stays and one who jumps in give the same odds, they count
--                   the same number of ways
module Opus.S3_NoBags where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Sigma using (_,_)
open import Opus.S2_AreaLaw using (sym; trans; cong)
open import Opus.S2_MustAnswer using (⊥; pred; _≤_)
open import Opus.S2_FewerSentences using (Fin; first; next)
open import Opus.S2_SamePrice using (cancel)

private
  absurd : {A : Set} → ⊥ → A
  absurd ()

-- ------------------------------------------------------- questions, as parts of a list

Part : Nat → Set
Part n = Fin n → Bool

one : Bool → Nat
one true = 1
one false = 0

size : ∀ n → Part n → Nat
size zero p = 0
size (suc n) p = one (p first) + size n (λ i → p (next i))

_within_ : ∀ {n} → Part n → Part n → Set
p within q = ∀ i → p i ≡ true → q i ≡ true

private
  data _⊑_ : Nat → Nat → Set where
    none : ∀ {b} → zero ⊑ b
    step : ∀ {a b} → a ⊑ b → suc a ⊑ suc b

  up : ∀ {a b} → a ⊑ b → a ⊑ suc b
  up none = none
  up (step l) = step (up l)

  no : ∀ {a} → suc a ⊑ a → ⊥
  no (step l) = no l

  smaller : ∀ n {p q : Part n} → p within q → size n p ⊑ size n q
  smaller zero w = none
  smaller (suc n) {p} {q} w with p first | q first | w first
  ... | true | true | _ = step (smaller n (λ i → w (next i)))
  ... | true | false | v = absurd (bad (v refl))
    where
    bad : false ≡ true → ⊥
    bad ()
  ... | false | true | _ = up (smaller n (λ i → w (next i)))
  ... | false | false | _ = smaller n (λ i → w (next i))

same-size : ∀ n {p q : Part n} → p within q → size n p ≡ size n q → q within p
same-size zero w e ()
same-size (suc n) {p} {q} w e = both (p first) refl (q first) refl
  where
  sp = size n (λ i → p (next i))
  sq = size n (λ i → q (next i))
  w′ : (λ i → p (next i)) within (λ i → q (next i))
  w′ i = w (next i)
  counts : ∀ {a b} → p first ≡ a → q first ≡ b → one a + sp ≡ one b + sq
  counts refl refl = e
  false≢true : false ≡ true → ⊥
  false≢true ()
  both : ∀ a → p first ≡ a → ∀ b → q first ≡ b → q within p
  both true pa true qb first t = pa
  both true pa true qb (next i) t = same-size n w′ (cong pred (counts pa qb)) i t
  both true pa false qb i t = absurd (false≢true (trans (sym qb) (w first pa)))
  both false pa true qb i t = absurd (no (subst⊑′ (counts pa qb) (smaller n w′)))
    where
    subst⊑′ : ∀ {a b c} → a ≡ b → a ⊑ c → b ⊑ c
    subst⊑′ refl l = l
  both false pa false qb first t = absurd (false≢true (trans (sym qb) t))
  both false pa false qb (next i) t = same-size n w′ (counts pa qb) i t

nothing-lost : ∀ n (ask : Nat → Part n)
  → (∀ t → ask (suc t) within ask t)                    -- from later on one cannot ask more
  → (∀ t → size n (ask (suc t)) ≡ size n (ask t))       -- all moments are alike in size
  → ∀ t → ask 0 within ask t
nothing-lost n ask fewer alike zero i a = a
nothing-lost n ask fewer alike (suc t) i a = same-size n (fewer t) (alike t) i (nothing-lost n ask fewer alike t i a)

-- ------------------------------------------------------------------ counting ways

private
  swap : ∀ x y z → x + (y + z) ≡ y + (x + z)
  swap zero y z = refl
  swap (suc x) y z = trans (cong suc (swap x y z)) (right y (x + z))
    where
    right : ∀ y w → suc (y + w) ≡ y + suc w
    right zero w = refl
    right (suc y) w = cong suc (right y w)

  more : ∀ k a → k * suc a ≡ k + k * a
  more zero a = refl
  more (suc k) a = cong suc (trans (cong (a +_) (more k a)) (swap a k (k * a)))

-- `bare` ways without the thing, and `left` ways of the edge for each of the thing's own ways
hovers : ∀ bare kinds left total → bare + kinds * suc left ≡ total → kinds ≤ total
hovers bare kinds left total e =
  (bare + kinds * left) , trans (swap kinds bare (kinds * left)) (trans (cong (bare +_) (sym (more kinds left))) e)

both-count : ∀ left a b → a * suc left ≡ b * suc left → a ≡ b
both-count left zero zero e = refl
both-count left zero (suc b) ()
both-count left (suc a) zero ()
both-count left (suc a) (suc b) e = cong suc (both-count left a b (cancel (suc left) e))
