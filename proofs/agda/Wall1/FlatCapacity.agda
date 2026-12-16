{-# OPTIONS --safe --without-K #-}

module Wall1.FlatCapacity where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import LawV2.SelfContainmentGenerativity using
  (¬_; ⊥; ⊥-elim; tt; sym; trans; cong; subst; _⊎_; inl; inr; _×_; _,_; _≤_; z≤n; s≤s
  ; ≤-refl; ≤-trans; Fin; fzero; fin-inj-le; Injective)
open import LawV2.WeakeningMarginalProvenance using
  (fin-sum-to; fin-sum-from; fin-sum-to-from; fin-sum-from-to)
open import Wall1.FlatHistory
open import Wall1.FlatResidual using (reflection; scan; window; fits; sync)

private variable
  n k b : Nat
  h g c d : Word
  s t : State

-- A recorder may depend on depth. We assume only that sharing a code
-- allows every future word legal at the first prefix at the second.
Faithful : {A : Set} → Nat → (Word → A) → Set
Faithful n save = ∀ {h g} → size h ≡ n → size g ≡ n → save h ≡ save g →
  (future : List Seal) → Legal (load h) future → Legal (load g) future

separate : {A : Set} {save : Word → A} → Faithful n save →
           size h ≡ n → size g ≡ n → save h ≡ save g → h ≡ g
separate {h = h} {g} ok p q e = reflection {h} {g} (trans p (sym q))
  (ok {h} {g} p q e (scan (load h) (window h)) (fits _ _))

power : Nat → Nat
power zero = 1
power (suc n) = power n + power n

-- The recorder is total. The inverse laws below restrict its domain
-- to the words of exactly the specified length.
encode : (n : Nat) → Word → Fin (power n)
encode zero _ = fzero
encode (suc n) [] = fin-sum-to {power n} {power n} (inl (encode n []))
encode (suc n) (false ∷ h) = fin-sum-to {power n} {power n} (inl (encode n h))
encode (suc n) (true ∷ h) = fin-sum-to {power n} {power n} (inr (encode n h))

decode : (n : Nat) → Fin (power n) → Word
decode zero _ = []
decode (suc n) i with fin-sum-from {power n} {power n} i
... | inl j = false ∷ decode n j
... | inr j = true ∷ decode n j

length : (n : Nat) (i : Fin (power n)) → size (decode n i) ≡ n
length zero _ = refl
length (suc n) i with fin-sum-from {power n} {power n} i
... | inl j = cong suc (length n j)
... | inr j = cong suc (length n j)

round : (n : Nat) (i : Fin (power n)) → encode n (decode n i) ≡ i
round zero fzero = refl
round (suc n) i with fin-sum-from {power n} {power n} i | fin-sum-to-from {power n} {power n} i
... | inl j | p rewrite round n j = p
... | inr j | p rewrite round n j = p

restore : (n : Nat) (h : Word) → size h ≡ n → decode n (encode n h) ≡ h
restore zero [] refl = refl
restore (suc n) (false ∷ h) refl
  rewrite fin-sum-from-to {power n} {power n} (inl (encode n h)) = cong (false ∷_) (restore n h refl)
restore (suc n) (true ∷ h) refl
  rewrite fin-sum-from-to {power n} {power n} (inr (encode n h)) = cong (true ∷_) (restore n h refl)

minimum : (n : Nat) (save : Word → Fin k) → Faithful n save → power n ≤ k
minimum n save ok = fin-inj-le (λ i → save (decode n i)) inject
  where
  inject : Injective {A = Fin (power n)} (λ i → save (decode n i))
  inject {i} {j} e = trans (sym (round n i)) (trans
    (cong (encode n) (separate {save = save} ok (length n i) (length n j) e)) (round n j))

attained : (n : Nat) → Faithful n (encode n)
attained n {h} {g} p q e xs = subst (λ t → Legal (load t) xs)
  (trans (sym (restore n h p)) (trans (cong (decode n) e) (restore n g q)))

private
  impossible : suc n ≤ n → ⊥
  impossible (s≤s p) = impossible p

  plus : ∀ m → suc zero ≤ n → suc m ≤ m + n
  plus zero p = p
  plus (suc m) p = s≤s (plus m p)

  positive : ∀ n → suc zero ≤ power n
  positive zero = ≤-refl
  positive (suc n) = ≤-trans (s≤s z≤n) (plus (power n) (positive n))

above : ∀ n → suc n ≤ power n
above zero = ≤-refl
above (suc n) = ≤-trans (s≤s (above n)) (plus (power n) (positive n))

-- Even if the decoder is told the height for free.
no-fixed : (k : Nat) (save : Word → Fin k) → ¬ Faithful k save
no-fixed k save ok = impossible (≤-trans (above k) (minimum k save ok))

-- A sharper obstruction for a b-bit memory. The family of inputs
-- already exceeds its capacity at depth b + 1.
bit-limit : (b : Nat) (save : Word → Fin (power b)) → ¬ Faithful (suc b) save
bit-limit b save ok = impossible
  (≤-trans (plus (power b) (positive b)) (minimum (suc b) save ok))

-- A bounded address space can index the entire record faithfully only
-- if distinct positions receive distinct addresses.
address-limit : (b : Nat) (loc : Fin (suc b) → Fin b) → ¬ Injective loc
address-limit b loc inj = impossible (fin-inj-le loc inj)

-- Sharpen the distinguishing horizon by retaining what the cursor
-- reveals before its first reset. Compare n + (n + 2) forced seals.
horizon : Nat → Nat
horizon n = n + suc (suc n)

scan-size : ∀ s n → size (scan s n) ≡ n
scan-size s zero = refl
scan-size s (suc n) = cong suc (scan-size (push s false) n)

private
  shorten : k ≤ n → Legal t (scan s n) → Legal t (scan s k)
  shorten z≤n _ = tt
  shorten {t = t} {s} (s≤s p) (q , r) =
    q , shorten {t = push t false} {s = push s false} p r

  cancel : ∀ {i j} → suc i ≡ suc j → i ≡ j
  cancel refl = refl

  raise : k ≤ n → k ≤ suc n
  raise z≤n = z≤n
  raise (s≤s p) = s≤s (raise p)

  length≤ : Suffix c h → size c ≤ size h
  length≤ same = ≤-refl
  length≤ (older p) = raise (length≤ p)

  mono : k ≤ n → ∀ m → k + m ≤ n + m
  mono {n = zero} z≤n _ = ≤-refl
  mono {n = suc n} z≤n m = raise (mono {n = n} z≤n m)
  mono (s≤s p) m = s≤s (mono p m)

  shift : ∀ k n → k + suc n ≡ suc (k + n)
  shift zero n = refl
  shift (suc k) n = cong suc (shift k n)

  -- Above k h g records that h and g share a suffix after k cells.
  data Above : Nat → Word → Word → Set where
    common : Above 0 h h
    front : ∀ {x y} → Above k h g → Above (suc k) (x ∷ h) (y ∷ g)

  align : Suffix c h → Suffix c g → size h ≡ size g →
          Σ Nat (λ m → Above m h g × (size c + m ≡ size h))
  align {c = c} same same _ = 0 , common , neutral (size c)
    where
    neutral : ∀ i → i + 0 ≡ i
    neutral zero = refl
    neutral (suc i) = cong suc (neutral i)
  align same (older p) e = ⊥-elim (impossible (subst (_≤ _) e (length≤ p)))
  align (older p) same e = ⊥-elim (impossible (subst (_≤ _) (sym e) (length≤ p)))
  align {c = c} (older p) (older q) e with align p q (cancel e)
  ... | m , a , r = suc m , front a , trans (shift (size c) m) (cong suc r)

  read-first : size c ≡ size d →
    Legal (state g d) (scan (state h c) (size c)) → c ≡ d
  read-first {c = []} {[]} _ _ = refl
  read-first {c = x ∷ c} {y ∷ d} p (a , r) with cong audit a
  ... | refl = cong (x ∷_) (read-first {c} {d} {g = false ∷ _} {h = false ∷ _} (cancel p) r)

  read-rest : Above k c d → Legal (state g d) (scan (state h c) k) → c ≡ d
  read-rest common _ = refl
  read-rest (front {x = x} p) (a , r) with cong audit a
  ... | refl = cong (x ∷_) (read-rest {g = false ∷ _} {h = false ∷ _} p r)

  -- Every pre-reset step adds one cell to the unread front and
  -- consumes one cursor cell. Hence exactly n cells remain at reset.
  finish : Above k h g → size d + k ≡ n →
           Legal (state g d) (scan (state h d) (size d + suc (suc n))) → h ≡ g
  finish {d = []} p refl (_ , r) =
    cong pop (read-rest {g = false ∷ _} {h = false ∷ _} (front {x = false} {y = false} p) r)
  finish {k} {d = x ∷ d} p e (_ , r) =
    cong pop (finish {d = d} (front {x = false} {y = false} p) (trans (shift (size d) k) e) r)

  reveal : size h ≡ size g → size c ≡ size d → Suffix c h → Suffix d g →
           Legal (state g d) (scan (state h c) (horizon (size h))) → h ≡ g
  reveal {h} {g} {c} {d} p q l r e with read-first {c} {d} {g} {h} q
    (shorten {t = state g d} {s = state h c}
      (≤-trans (length≤ l) (grow (size h) (suc (suc (size h))))) e)
    where
    grow : ∀ i j → i ≤ i + j
    grow zero j = z≤n
    grow (suc i) j = s≤s (grow i j)
  ... | refl with align l r p
  ... | m , a , b = finish {d = c} a b
    (shorten {t = state g c} {s = state h c} (mono (length≤ l) _) e)

bounded : size h ≡ size g →
          Legal (load g) (scan (load h) (horizon (size h))) → h ≡ g
bounded {h} {g} p e with load h | load g | retained h | retained g | sync {h} {g} p | backed h | backed g
... | state _ c | state _ d | refl | refl | q | l | r = reveal {h} {g} {c} {d} p q l r e

-- It suffices that equal codes accept each other's single prescribed
-- all-zero continuation, without postulating agreement on other tests.
Probe : {A : Set} → Nat → (Word → A) → Set
Probe n save = ∀ {h g} → size h ≡ n → size g ≡ n → save h ≡ save g →
  Legal (load g) (scan (load h) (horizon n))

probe-sufficient : {A : Set} (save : Word → A) → Probe n save → Faithful n save
probe-sufficient save check {h} {g} refl q e xs =
  subst (λ t → Legal (load t) xs) (bounded {h} {g} (sym q) (check {h} {g} refl q e))

probe-minimum : (n : Nat) (save : Word → Fin k) → Probe n save → power n ≤ k
probe-minimum n save check = minimum n save (probe-sufficient save check)
