{-# OPTIONS --safe --without-K #-}

-- A conserved amount that nothing outside shows takes up room.
--
--   1. A region that emits m quanta, each carrying at most one unit
--      either way, changes the amount it holds by at most m. This is
--      bookkeeping. It holds however the emission is biased.
--   2. So loads that lie too far apart for the quanta to bridge are
--      still different amounts at the end. No more such loads can have
--      gone in than there are end states.
--   3. If any amount can go in while at most half as many quanta come
--      out, no finite number of end states is enough. Then the amount
--      is not conserved exactly.
--   4. The limit on end states is needed: a remnant that may have any
--      number of them simply keeps what it was given.
--   5. In positive form: with more loads than end states, two different
--      loads end in one and the same state.
--
-- Nothing here uses quantum theory or says how the emission works.
--
-- Point 3 is a statement about bookkeeping, not yet about black holes. A
-- hole that is formed from matter, or fed with it, emits more quanta than
-- the units it takes in (verification/probes_opus/t027_how_strongly.py).
-- For holes, point 2 applies with the spread of an unbiased emission.
module Opus.HiddenCharge where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.SelfContainmentGenerativity
  using (⊥; ⊥-elim; ¬_; _×_; _,_; _⊎_; inl; inr; cong; sym; trans; subst
        ; _≤_; z≤n; s≤s; ≤-refl; ≤-trans; _<_; Fin; fzero; fsuc; fin-inj-le)

private
  irreflexive : ∀ {n} → ¬ (suc n ≤ n)
  irreflexive (s≤s p) = irreflexive p

  step : ∀ {n} → n ≤ suc n
  step {zero} = z≤n
  step {suc n} = s≤s step

  push : ∀ k {a b} → a ≤ b → k + a ≤ k + b
  push zero p = p
  push (suc k) p = s≤s (push k p)

  after : ∀ k n → n ≤ k + n
  after zero n = ≤-refl
  after (suc k) n = ≤-trans (after k n) step

  +-suc : ∀ a b → a + suc b ≡ suc (a + b)
  +-suc zero b = refl
  +-suc (suc a) b = cong suc (+-suc a b)

  +-assoc : ∀ a b c → (a + b) + c ≡ a + (b + c)
  +-assoc zero b c = refl
  +-assoc (suc a) b c = cong suc (+-assoc a b c)

  +-comm : ∀ a b → a + b ≡ b + a
  +-comm zero zero = refl
  +-comm zero (suc b) = cong suc (+-comm zero b)
  +-comm (suc a) b = trans (cong suc (+-comm a b)) (sym (+-suc b a))

  same : ∀ {a b} → a ≡ b → a ≤ b
  same refl = ≤-refl

  shuffle : ∀ a b c → a + (b + c) ≡ c + (b + a)
  shuffle a b c = trans (+-comm a (b + c)) (trans (cong (_+ a) (+-comm b c)) (+-assoc c b a))

  both : ∀ {a b c d} → a ≤ b → c ≤ d → a + c ≤ b + d
  both {b = b} {c} z≤n q = ≤-trans q (after b _)
  both (s≤s p) q = s≤s (both p q)

  compare : ∀ a b → (a ≤ b) ⊎ (b < a)
  compare zero b = inl z≤n
  compare (suc a) zero = inr (s≤s z≤n)
  compare (suc a) (suc b) with compare a b
  ... | inl p = inl (s≤s p)
  ... | inr p = inr (s≤s p)

  drop : ∀ k {a b} → k + a ≤ k + b → a ≤ b
  drop zero p = p
  drop (suc k) (s≤s p) = drop k p

  four : Nat → Nat
  four zero = 1
  four (suc i) = (four i + four i) + (four i + four i)

  positive : ∀ i → 0 < four i
  positive zero = s≤s z≤n
  positive (suc i) = ≤-trans (positive i) (≤-trans (after (four i) (four i)) (after (four i + four i) _))

  grows : ∀ i j → i < j → (four i + four i) + (four i + four i) ≤ four j
  grows i (suc j) (s≤s le) with split le
    where
    split : ∀ {i j} → i ≤ j → (i ≡ j) ⊎ (i < j)
    split {j = zero} z≤n = inl refl
    split {j = suc j} z≤n = inr (s≤s z≤n)
    split (s≤s p) with split p
    ... | inl e = inl (cong suc e)
    ... | inr q = inr (s≤s q)
  ... | inl refl = ≤-refl
  ... | inr lt = ≤-trans (grows i j lt) (≤-trans (after (four j) (four j)) (after (four j + four j) _))

  -- If b is at least 4a, and p, q are at most half of a and b, then
  -- a + p + q stays below b.
  wide : ∀ a b p q → 0 < a → p + p ≤ a → q + q ≤ b → (a + a) + (a + a) ≤ b → (a + (p + q)) < b
  wide a b p q pos hp hq far with compare b (a + (p + q))
  ... | inr lt = lt
  ... | inl le = ⊥-elim (irreflexive (≤-trans (≤-trans one far) short))
    where
    -- Twice the bad inequality, with the halves replaced.
    twice : b + b ≤ ((a + a) + a) + b
    twice = ≤-trans (both le le) (≤-trans (same (regroup a p q))
      (both (push (a + a) hp) hq))
      where
      regroup : ∀ a p q → (a + (p + q)) + (a + (p + q)) ≡ ((a + a) + (p + p)) + (q + q)
      regroup a p q = trans (pair a (p + q)) (trans (cong ((a + a) +_) (pair p q))
        (sym (+-assoc (a + a) (p + p) (q + q))))
        where
        pair : ∀ x y → (x + y) + (x + y) ≡ (x + x) + (y + y)
        pair x y = trans (+-assoc x y (x + y))
          (trans (cong (x +_) (trans (sym (+-assoc y x y)) (trans (cong (_+ y) (+-comm y x)) (+-assoc x y y))))
                 (sym (+-assoc x x (y + y))))
    short : b ≤ (a + a) + a
    short = drop b (subst (λ z → b + b ≤ z) (+-comm ((a + a) + a) b) twice)
    one : suc ((a + a) + a) ≤ (a + a) + (a + a)
    one = subst (λ z → suc ((a + a) + a) ≤ z) (+-assoc (a + a) a a)
      (subst (λ z → z ≤ ((a + a) + a) + a) (+-comm ((a + a) + a) 1) (push ((a + a) + a) pos))

  number : ∀ {n} → Fin n → Nat
  number fzero = zero
  number (fsuc i) = suc (number i)

  below : ∀ {n} (i : Fin n) → number i < n
  below fzero = s≤s z≤n
  below (fsuc i) = s≤s (below i)

  order : ∀ {n} (i j : Fin n) → (i ≡ j) ⊎ ((number i < number j) ⊎ (number j < number i))
  order fzero fzero = inl refl
  order fzero (fsuc j) = inr (inl (s≤s z≤n))
  order (fsuc i) fzero = inr (inr (s≤s z≤n))
  order (fsuc i) (fsuc j) with order i j
  ... | inl e = inl (cong fsuc e)
  ... | inr (inl p) = inr (inl (s≤s p))
  ... | inr (inr p) = inr (inr (s≤s p))

------------------------------------------------------------------------
-- 1. Bookkeeping

module Region {State : Set} (held : State → Nat) where

  -- `Emits m s t`: from s to t, with at most m quanta leaving. A quantum
  -- carries at most one unit, of either sign. Other changes are free as
  -- long as the amount stays the same.
  data Emits : Nat → State → State → Set where
    rest : ∀ {s} → Emits 0 s s
    change : ∀ {m s t u} → held s ≡ held t → Emits m t u → Emits m s u
    quantum : ∀ {m s t u} → held s ≤ suc (held t) → held t ≤ suc (held s) →
              Emits m t u → Emits (suc m) s u

  drift : ∀ {m s t} → Emits m s t → (held s ≤ m + held t) × (held t ≤ m + held s)
  drift rest = ≤-refl , ≤-refl
  drift {m} {t = u} (change e rest') with drift rest'
  ... | down , up = subst (λ x → x ≤ m + held u) (sym e) down
                  , subst (λ x → held u ≤ m + x) (sym e) up
  drift (quantum {m} {s} p q rest') with drift rest'
  ... | down , up = ≤-trans p (s≤s down)
                  , ≤-trans up (≤-trans (push m q) (same (+-suc m (held s))))

  private
    lost : ∀ {A B : Set} → A × B → A
    lost (a , _) = a
    gained : ∀ {A B : Set} → A × B → B
    gained (_ , b) = b

  ----------------------------------------------------------------------
  -- 2. Room for hidden amounts

  -- K loads went in. Load i is an amount `load i`, and at most `quanta i`
  -- quanta left before the end. `Spread` says that the loads lie too far
  -- apart for the quanta to bridge.
  Spread : Nat → (Nat → Nat) → (Nat → Nat) → Set
  Spread K load quanta = ∀ i j → i < j → j < K → (load i + (quanta i + quanta j)) < load j

  module _ {N : Nat} (label : State → Fin N) (tells : ∀ s t → label s ≡ label t → held s ≡ held t) where

    room : ∀ {K} load quanta → Spread K load quanta → (begin end : Fin K → State) →
      (∀ i → held (begin i) ≡ load (number i)) → (∀ i → Emits (quanta (number i)) (begin i) (end i)) →
      K ≤ N
    room {K} load quanta spread begin end loaded emits = fin-inj-le (λ i → label (end i)) apart
      where
      -- Two loads whose end states hold the same amount were not spread.
      clash : ∀ i j → number i < number j → ¬ (held (end i) ≡ held (end j))
      clash i j lt e = irreflexive (≤-trans (spread (number i) (number j) lt (below j)) reach)
        where
        reach : load (number j) ≤ load (number i) + (quanta (number i) + quanta (number j))
        reach = subst (λ z → z ≤ load (number i) + (quanta (number i) + quanta (number j)))
          (loaded j)
          (≤-trans (lost (drift (emits j)))
            (subst (λ z → quanta (number j) + z ≤ _) e
              (≤-trans (push (quanta (number j)) (gained (drift (emits i))))
                (subst (λ z → quanta (number j) + (quanta (number i) + z) ≤ _) (sym (loaded i))
                  (same (shuffle (quanta (number j)) (quanta (number i)) (load (number i))))))))
      apart : ∀ {i j} → label (end i) ≡ label (end j) → i ≡ j
      apart {i} {j} e with order i j
      ... | inl equal = equal
      ... | inr (inl lt) = ⊥-elim (clash i j lt (tells _ _ e))
      ... | inr (inr lt) = ⊥-elim (clash j i lt (sym (tells _ _ e)))

    ------------------------------------------------------------------------
    -- 3. No finite number of states is enough

    -- Suppose any amount can be put in while at most half as many quanta
    -- come out, however these are biased. Then the bookkeeping cannot
    -- hold every time: the amount is not conserved exactly.
    not-conserved : (quanta : Nat → Nat) → (∀ a → quanta a + quanta a ≤ a) →
      ¬ (∀ a → Σ State λ s → Σ State λ t → (held s ≡ a) × Emits (quanta a) s t)
    not-conserved quanta few hole = irreflexive (room four (λ i → quanta (four i)) spread
      (λ i → fst (hole (four (number i))))
      (λ i → fst (snd (hole (four (number i)))))
      (λ i → lost (snd (snd (hole (four (number i))))))
      (λ i → gained (snd (snd (hole (four (number i)))))))
      where
      spread : Spread (suc N) four (λ i → quanta (four i))
      spread i j lt _ = wide (four i) (four j) (quanta (four i)) (quanta (four j))
        (positive i) (few (four i)) (few (four j)) (grows i j lt)

------------------------------------------------------------------------
-- 4. Without a limit on the end states there is no contradiction

module Remnant where
  open Region {Nat} (λ n → n)

  keeps : ∀ a → Σ Nat λ s → Σ Nat λ t → (s ≡ a) × Emits 0 s t
  keeps a = a , a , refl , rest

------------------------------------------------------------------------
-- 5. Two loads that end alike

private
  look : ∀ n {P : Fin n → Set} → (∀ i → P i ⊎ (¬ P i)) → (Σ (Fin n) P) ⊎ (∀ i → ¬ P i)
  look zero d = inr λ ()
  look (suc n) d with d fzero | look n (λ i → d (fsuc i))
  ... | inl p | _ = inl (fzero , p)
  ... | inr _ | inl (i , p) = inl (fsuc i , p)
  ... | inr no | inr none = inr λ { fzero → no ; (fsuc i) → none i }

  same? : ∀ {n} (i j : Fin n) → (i ≡ j) ⊎ (¬ (i ≡ j))
  same? fzero fzero = inl refl
  same? fzero (fsuc j) = inr λ ()
  same? (fsuc i) fzero = inr λ ()
  same? (fsuc i) (fsuc j) with same? i j
  ... | inl e = inl (cong fsuc e)
  ... | inr ne = inr λ { refl → ne refl }

-- `end i` is the end state after load i.
two-end-alike : ∀ {K N} → N < K → (end : Fin K → Fin N) →
  Σ (Fin K) λ i → Σ (Fin K) λ j → (¬ (i ≡ j)) × (end i ≡ end j)
two-end-alike {K} {N} more end with look K row
  where
  clash : ∀ i j → ((¬ (i ≡ j)) × (end i ≡ end j)) ⊎ (¬ ((¬ (i ≡ j)) × (end i ≡ end j)))
  clash i j with same? i j | same? (end i) (end j)
  ... | inl e | _ = inr λ { (ne , _) → ne e }
  ... | inr ne | inl hit = inl (ne , hit)
  ... | inr _ | inr miss = inr λ { (_ , hit) → miss hit }
  row : ∀ i → (Σ (Fin K) λ j → (¬ (i ≡ j)) × (end i ≡ end j)) ⊎
              (¬ (Σ (Fin K) λ j → (¬ (i ≡ j)) × (end i ≡ end j)))
  row i with look K (clash i)
  ... | inl found = inl found
  ... | inr none = inr λ { (j , hit) → none j hit }
... | inl (i , j , found) = i , j , found
... | inr none = ⊥-elim (irreflexive (≤-trans more (fin-inj-le end apart)))
  where
  apart : ∀ {i j} → end i ≡ end j → i ≡ j
  apart {i} {j} hit with same? i j
  ... | inl e = e
  ... | inr ne = ⊥-elim (none i (j , ne , hit))
