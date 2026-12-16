{-# OPTIONS --safe --without-K #-}

-- Keep the expected live history q fixed while the consumer varies
-- only the source. A positive answer determines the missing suffix
-- uniquely. Its location in q is enough to answer all future requests.
module Wall1.PrefixRecord where

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (_,_)
open import LawV2.SelfContainmentGenerativity using
  (¬_; ⊥; ⊥-elim; _⊎_; inl; inr; cong; sym; trans; _≤_; z≤n; s≤s;
   Fin; fzero; fsuc; Injective; fin-inj-le)
open import Wall1.DirectedEvidence using (Dec)
open import Wall1.UnitFactors hiding (suffix)
open import Wall1.RetentionView

private
  variable
    i k n : Nat

-- Find the only possible suffix by descending the right branch.
-- Equality of the whole graft checks every other branch as well.
tail : Nat → Live → Live
tail zero q = q
tail (suc n) eye = eye
tail (suc n) (pad b) = tail n b
tail (suc n) (fork a b) = tail n b

suffix : ∀ v t → tail (depth v) (v ∙ t) ≡ t
suffix eye t = refl
suffix (pad b) t = suffix b t
suffix (fork a b) t = suffix b t

rebuild : ∀ v q → v ≼ q → v ∙ tail (depth v) q ≡ q
rebuild v .(v ∙ t) (t , refl) = cong (v ∙_) (suffix v t)

prefix : ∀ v q → Dec (v ≼ q)
prefix v q with eq (v ∙ tail (depth v) q) q
... | inl e = inl (tail (depth v) q , e)
... | inr no = inr (λ h → no (rebuild v q h))

-- These decisions also supply the general Policy.Decide construction
-- for all four schedules. A source move to the point never isolates.
joint? : ∀ q v → Dec (Policy.Visible (joint q) v)
joint? q v with equal v (up q)
... | inl refl = inl (initial q)
... | inr no = inr (λ h → no (together q v h))

source? : ∀ q v → Dec (Policy.Visible (source q) v)
source? q pt = inr (λ { (_ , _ , _ , ()) })
source? q (up v) with prefix v q
... | inl h = inl (source-if v q h)
... | inr no = inr (λ h → no (source-only v q h))

expectation? : ∀ q v → Dec (Policy.Visible (expectation q) v)
expectation? q pt = inl (point-visible q)
expectation? q (up v) with prefix q v
... | inl h = inl (expected-if v q h)
... | inr no = inr (λ h → no (expected-only v q h))

separate? : ∀ q v → Dec (Policy.Visible (separate q) v)
separate? q pt = inl (both-point q)
separate? q (up v) with prefix v q | prefix q v
... | inl h | _ = inl (both-if v q (inl h))
... | _ | inl h = inl (both-if v q (inr h))
... | inr l | inr r = inr (λ h → reject (both-only v q h))
  where
  reject : ¬ ((v ≼ q) ⊎ (q ≼ v))
  reject (inl h) = l h
  reject (inr h) = r h

num : Fin n → Nat
num fzero = zero
num (fsuc i) = suc (num i)

position : ∀ i → i ≤ n → Fin (suc n)
position zero z≤n = fzero
position (suc i) (s≤s h) = fsuc (position i h)

private
  number : ∀ i (h : i ≤ n) → num (position i h) ≡ i
  number zero z≤n = refl
  number (suc i) (s≤s h) = cong suc (number i h)

  bound : ∀ v q → v ≼ q → depth v ≤ depth q
  bound eye q h = z≤n
  bound (pad b) .(pad (b ∙ t)) (t , refl) = s≤s (bound b _ (t , refl))
  bound (fork a b) .(fork (a ∙ t) (b ∙ t)) (t , refl) = s≤s (bound b _ (t , refl))

  slot : ∀ v q → v ≼ q → Fin (suc (depth q))
  slot v q h = position (depth v) (bound v q h)

  lookup : ∀ v q h → v ∙ tail (num (slot v q h)) q ≡ q
  lookup v q h rewrite number (depth v) (bound v q h) = rebuild v q h

-- Zero is the single negative row, shared by the point and all
-- nonprefixes. The other rows address a position in the public q.
save : ∀ q → Form → Fin (suc (suc (depth q)))
save q pt = fzero
save q (up v) with prefix v q
... | inl h = fsuc (slot v q h)
... | inr _ = fzero

answer : ∀ q → Fin (suc (suc (depth q))) → Form → Set
answer q fzero t = ⊥
answer q (fsuc i) t = t ≡ up (tail (num i) q)

answer? : ∀ q i t → Dec (answer q i t)
answer? q fzero t = inr (λ e → e)
answer? q (fsuc i) t = equal t (up (tail (num i) q))

sound : ∀ q v t → answer q (save q v) t → Hit v (source q t)
sound q pt t ()
sound q (up v) t e with prefix v q
... | inl h = trans (cong (up v ·_) e) (cong up (lookup v q h))
... | inr _ = ⊥-elim e

complete : ∀ q v t → Hit v (source q t) → answer q (save q v) t
complete q pt t ()
complete q (up v) pt ()
complete q (up v) (up t) e with prefix v q
... | inl h = cong up (left-cancel v (trans (un-up e) (sym (lookup v q h))))
... | inr no = ⊥-elim (no (t , un-up e))

-- Even if some positions are unused, no two distinct stored values
-- can represent the same observable history.
private
  outside : ∀ q v → ¬ Policy.Visible (source q) v → save q v ≡ fzero
  outside q pt no = refl
  outside q (up v) no with prefix v q
  ... | inl h = ⊥-elim (no (source-if v q h))
  ... | inr _ = refl

minimal : ∀ q v w → Policy.Passes (source q) v w → Policy.Passes (source q) w v →
          save q v ≡ save q w
minimal q v w l r with source? q v | source? q w
... | inl h | _ = cong (save q) (Policy.singles (source q) h l)
... | _ | inl h = cong (save q) (sym (Policy.singles (source q) h r))
... | inr x | inr y = trans (outside q v x) (sym (outside q w y))

-- The worst case at each depth is attained by iterating R(*,_).
tower : Nat → Live
tower zero = eye
tower (suc i) = pad (tower i)

tower-depth : ∀ n → depth (tower n) ≡ n
tower-depth zero = refl
tower-depth (suc n) = cong suc (tower-depth n)

samples : Fin (suc (suc n)) → Form
samples fzero = pt
samples (fsuc i) = up (tower (num i))

tower-inj : Injective tower
tower-inj {i} {j} e = trans (sym (tower-depth i)) (trans (cong depth e) (tower-depth j))

num-inj : Injective (num {n})
num-inj {x = fzero} {fzero} _ = refl
num-inj {x = fsuc i} {fsuc j} e = cong fsuc (num-inj (pred e))
  where
  pred : ∀ {a b} → suc a ≡ suc b → a ≡ b
  pred refl = refl

private
  below : ∀ (i : Fin (suc n)) → num i ≤ n
  below fzero = z≤n
  below {suc n} (fsuc i) = s≤s (below i)

  shorter : i ≤ n → tower i ≼ tower n
  shorter {n = n} z≤n = tower n , refl
  shorter (s≤s h) with shorter h
  ... | t , e = t , cong pad e

  visible : ∀ (i : Fin (suc n)) → Policy.Visible (source (tower n)) (up (tower (num i)))
  visible i = source-if _ _ (shorter (below i))

-- No syntax or algorithm for the decoder is assumed.
record Reader (q : Live) (k : Nat) : Set₁ where
  constructor reader
  field
    store : Form → Fin k
    yes : Fin k → Form → Set
    correct : ∀ v t → yes (store v) t → Hit v (source q t)
    total : ∀ v t → Hit v (source q t) → yes (store v) t

upper : ∀ q → Reader q (suc (suc (depth q)))
upper q = reader (save q) (answer q) (sound q) (complete q)

attained : ∀ n → Reader (tower n) (suc (suc n))
attained n = resize (tower-depth n) (upper (tower n))
  where
  resize : ∀ {i j} → i ≡ j → Reader (tower n) (suc (suc i)) → Reader (tower n) (suc (suc j))
  resize refl r = r

lower : ∀ n → Reader (tower n) k → suc (suc n) ≤ k
lower {k} n (reader store yes correct total) = fin-inj-le pick inject
  where
  module R = Policy.Reader (source (tower n)) store yes correct total
  pick : Fin (suc (suc n)) → Fin k
  pick i = store (samples i)
  apart : ∀ (i : Fin (suc n)) v → pick (fsuc i) ≡ store v → up (tower (num i)) ≡ v
  apart i v = R.must (visible i)
  no-point : ∀ (i : Fin (suc n)) → ¬ (up (tower (num i)) ≡ pt)
  no-point i ()
  inject : Injective pick
  inject {fzero} {fzero} _ = refl
  inject {fzero} {fsuc i} e = ⊥-elim (no-point i (apart i pt (sym e)))
  inject {fsuc i} {fzero} e = ⊥-elim (no-point i (apart i pt e))
  inject {fsuc i} {fsuc j} e =
    cong fsuc (num-inj (tower-inj (un-up (apart i (up (tower (num j))) e))))
