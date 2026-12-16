{-# OPTIONS --safe --without-K #-}

module Wall1.FlatPorts where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc; _*_)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import LawV2.SelfContainmentGenerativity
  using (⊥; ⊥-elim; ¬_; _×_; _,_; _⊎_; inl; inr; sym; trans; cong;
         _≤_; z≤n; s≤s; ≤-refl; ≤-trans; _<_; Fin; fzero; fsuc)
open import Wall1.Marginal
  using (Gain; Productive; _⊑_; Packing; Count; Scaled)

-- The experiment supplies a probe to the sealed register. A client
-- sees only the match results released by that register. A tape is a
-- convenient extension of finite data: nothing beyond the prefix is
-- consulted. None of the indices or functions is an object type.
Tape : Set
Tape = Nat → Bool

match : Bool → Bool → Bool
match false false = true
match true true = true
match _ _ = false

compare-at : Tape → Tape → Tape
compare-at stored probe i = match (stored i) (probe i)

realize : Tape → Tape → Tape
realize stored desired i = match (stored i) (desired i)

realized : ∀ stored desired i → compare-at stored (realize stored desired) i ≡ desired i
realized stored desired i with stored i | desired i
... | true | true = refl
... | true | false = refl
... | false | true = refl
... | false | false = refl

Same : Nat → Tape → Tape → Set
Same n x y = ∀ i → i < n → x i ≡ y i

-- Arbitrary old postprocessing is allowed, provided that it has no
-- direct access to the unexposed probe coordinates.
Factors : Nat → (Tape → Bool) → Set
Factors n f = ∀ x y → Same n x y → f x ≡ f y

Test : Set
Test = Nat × Nat

Ports Pairs : Nat → Test → Set
Ports n (i , j) = (i ≡ j) × (j < n)
Pairs n (i , j) = (i ≤ j) × (j < n)

ports-wk : ∀ {n m} → n ≤ m → Ports n ⊑ Ports m
ports-wk l _ (e , h) = e , ≤-trans h l

pairs-wk : ∀ {n m} → n ≤ m → Pairs n ⊑ Pairs m
pairs-wk l _ (e , h) = e , ≤-trans h l

diagonal : ∀ n → Ports n ⊑ Pairs n
diagonal n _ (refl , h) = ≤-refl , h

private
  _∧_ : Bool → Bool → Bool
  true ∧ b = b
  false ∧ _ = false

run : Test → Tape → Bool
run (i , j) x = x i ∧ x j

singleton : ∀ i x → run (i , i) x ≡ x i
singleton i x with x i
... | true = refl
... | false = refl

Apart : Test → Test → Set
Apart q r = Σ Tape λ x → ¬ (run q x ≡ run r x)

private
  absurd : ¬ (true ≡ false)
  absurd ()

  swap : ∀ {q r} → Apart q r → Apart r q
  swap (x , p) = x , λ e → p (sym e)

  never : ∀ {n} → ¬ (n < n)
  never (s≤s p) = never p

  order : (i j : Nat) → (i < j) ⊎ (i ≡ j) ⊎ (j < i)
  order zero zero = inr (inl refl)
  order zero (suc _) = inl (s≤s z≤n)
  order (suc _) zero = inr (inr (s≤s z≤n))
  order (suc i) (suc j) with order i j
  ... | inl l = inl (s≤s l)
  ... | inr (inl e) = inr (inl (cong suc e))
  ... | inr (inr l) = inr (inr (s≤s l))

  -- Two probes detect the minimum and maximum of the support.
  le : Nat → Nat → Bool
  le zero _ = true
  le (suc _) zero = false
  le (suc i) (suc j) = le i j

  yes : ∀ {i j} → i ≤ j → le i j ≡ true
  yes z≤n = refl
  yes (s≤s p) = yes p

  no : ∀ {i j} → i < j → le j i ≡ false
  no {zero} (s≤s _) = refl
  no {suc i} (s≤s p) = no p

  low : ∀ {i j k l} → i ≤ j → k ≤ l → i < k → Apart (i , j) (k , l)
  low {i} {j} {k} {l} a b h = le k , rejects
    where
    rejects : ¬ (run (i , j) (le k) ≡ run (k , l) (le k))
    rejects rewrite no h | yes (≤-refl {k}) | yes b = λ e → absurd (sym e)

  high : ∀ {i j k l} → i ≤ j → k ≤ l → j < l → Apart (i , j) (k , l)
  high {i} {j} {k} {l} a b h = (λ x → le x j) , rejects
    where
    rejects : ¬ (run (i , j) (λ x → le x j) ≡ run (k , l) (λ x → le x j))
    rejects rewrite yes a | yes (≤-refl {j}) | no h with le k j
    ... | true = absurd
    ... | false = absurd

separate : ∀ {n q r} → Pairs n q → Pairs n r → ¬ (q ≡ r) → Apart q r
separate {q = i , j} {r = k , l} (a , _) (b , _) ne with order i k | order j l
... | inl p | _ = low a b p
... | inr (inr p) | _ = swap (low b a p)
... | _ | inl p = high a b p
... | _ | inr (inr p) = swap (high b a p)
... | inr (inl refl) | inr (inl refl) = ⊥-elim (ne refl)

apart-on-register : ∀ stored {q r} → Apart q r →
  Σ Tape λ probe → ¬ (run q (compare-at stored probe) ≡ run r (compare-at stored probe))
apart-on-register stored {q} {r} (x , ne) = realize stored x ,
  λ e → ne (trans (sym (test q)) (trans e (test r)))
  where
  test : ∀ t → run t (compare-at stored (realize stored x)) ≡ run t x
  test (i , j) rewrite realized stored x i | realized stored x j = refl

-- Every visible pair is computable from the revealed prefix.
reads : ∀ {n q} → Pairs n q → Factors n (run q)
reads {q = i , j} (h , k) x y p rewrite p i (≤-trans (s≤s h) k) | p j k = refl

-- Exactly one independent binary coordinate is added. Either answer
-- can extend ANY old reply vector. With that answer fixed, *every*
-- new observable is fixed, including all pairwise conjunctions.
free-bit : ∀ n x b → Σ Tape (λ y → Same n x y × (y n ≡ b))
free-bit n x b = y , (agree , fresh)
  where
  y : Tape
  y i with le (suc i) n
  ... | true = x i
  ... | false = b

  agree : Same n x y
  agree i p rewrite yes p = refl

  fresh : y n ≡ b
  fresh rewrite no (≤-refl {suc n}) = refl

determines : ∀ {n x y} → Same n x y → x n ≡ y n → Same (suc n) x y
determines {n} old bit i (s≤s p) with order i n
... | inl h = old i h
... | inr (inl refl) = bit
... | inr (inr h) = ⊥-elim (never (≤-trans h p))

private
  last : ∀ {n i} → i < suc n → ¬ (i < n) → i ≡ n
  last {n} {i} (s≤s h) ne with order i n
  ... | inl p = ⊥-elim (ne p)
  ... | inr (inl p) = p
  ... | inr (inr p) = ⊥-elim (never (≤-trans p h))

  edge : ∀ {n i j} → Gain (Pairs n) (Pairs (suc n)) (i , j) → j ≡ n
  edge ((a , b) , ne) = last b (λ p → ne (a , p))

  zero-suffix : Nat → Tape
  zero-suffix n i = le (suc i) n

  vanish : ∀ i n → run (i , n) (zero-suffix n) ≡ false
  vanish i n rewrite no (≤-refl {suc n}) with zero-suffix n i
  ... | false = refl
  ... | true = refl

-- Even a postprocessor of unbounded complexity cannot obtain a new
-- comparison from the old match vector. Both tapes are realizable
-- against exactly the same stored labels.
new-pair : ∀ {n q} → Gain (Pairs n) (Pairs (suc n)) q → ¬ Factors n (run q)
new-pair {n} {i , j} p with edge p
... | refl = λ f → absurd (trans (f (λ _ → true) (zero-suffix n)
                                      (λ k h → sym (yes h))) (vanish i n))

ports-pairs : ∀ {n} → Gain (Ports n) (Ports (suc n)) ⊑ Gain (Pairs n) (Pairs (suc n))
ports-pairs _ ((refl , h) , ne) = (≤-refl , h) , (λ { (_ , p) → ne (refl , p) })

new-port : ∀ {n q} → Gain (Ports n) (Ports (suc n)) q → ¬ Factors n (run q)
new-port {n} {q} p = new-pair {n} {q} (ports-pairs q p)

frontier : ∀ n → Gain (Ports n) (Ports (suc n)) (n , n)
frontier n = (refl , ≤-refl) , λ { (_ , h) → never h }

ports-gain : ∀ n → Productive (Ports n) (Ports (suc n))
ports-gain n = (n , n) , frontier n

pairs-gain : ∀ n → Productive (Pairs n) (Pairs (suc n))
pairs-gain n = (n , n) , ports-pairs (n , n) (frontier n)

private
  index : ∀ {n} → Fin n → Nat
  index fzero = zero
  index (fsuc i) = suc (index i)

  index-bound : ∀ {n} (i : Fin n) → index i < n
  index-bound fzero = s≤s z≤n
  index-bound (fsuc i) = s≤s (index-bound i)

  encode : ∀ {i n} → i < n → Fin n
  encode {zero} (s≤s _) = fzero
  encode {suc i} (s≤s p) = fsuc (encode p)

  decode : ∀ {i n} (p : i < n) → index (encode p) ≡ i
  decode {zero} (s≤s _) = refl
  decode {suc i} (s≤s p) = cong suc (decode p)

  injective : ∀ {n} {i j : Fin n} → index i ≡ index j → i ≡ j
  injective {i = fzero} {fzero} _ = refl
  injective {i = fzero} {fsuc j} ()
  injective {i = fsuc i} {fzero} ()
  injective {i = fsuc i} {fsuc j} p = cong fsuc (injective (cancel p))
    where
    cancel : ∀ {i j} → suc i ≡ suc j → i ≡ j
    cancel refl = refl

  single-code : ∀ {n q} → Gain (Ports n) (Ports (suc n)) q → q ≡ (n , n)
  single-code ((refl , b) , ne) with last b (λ p → ne (refl , p))
  ... | refl = refl

  equal-single : ∀ {n q r} → Gain (Ports n) (Ports (suc n)) q →
    Gain (Ports n) (Ports (suc n)) r → ¬ Apart q r
  equal-single p w (x , ne) =
    ne (cong (λ t → run t x) (trans (single-code p) (sym (single-code w))))

ports-count : ∀ n → Count Apart (Gain (Ports n) (Ports (suc n))) 1
ports-count n = record
  { representatives = (λ _ → n , n) , ((λ _ → frontier n) , one)
  ; number = λ _ _ → fzero
  ; separates = λ _ _ p w a _ → equal-single p w a }
  where
  one : (i j : Fin 1) → ¬ (i ≡ j) → Apart (n , n) (n , n)
  one fzero fzero ne = ⊥-elim (ne refl)
  one (fsuc ()) _ _
  one _ (fsuc ()) _

module Row (n : Nat) where
  Fresh : Test → Set
  Fresh = Gain (Pairs n) (Pairs (suc n))

  query : Fin (suc n) → Test
  query i = index i , n

  legal : ∀ i → Fresh (query i)
  legal i with index-bound i
  ... | s≤s h = (h , ≤-refl) , λ { (_ , p) → never p }

  choose : ∀ q → Fresh q → Fin (suc n)
  choose _ ((h , p) , _) = encode (≤-trans (s≤s h) p)

  complete : ∀ q (p : Fresh q) → query (choose q p) ≡ q
  complete (i , j) e@((h , p) , _) with edge e
  ... | refl = cong (λ k → k , n) (decode (≤-trans (s≤s h) p))

  keep-apart : ∀ q r (p : Fresh q) (w : Fresh r) → Apart q r → ¬ (choose q p ≡ choose r w)
  keep-apart q r p w (x , ne) eq = ne (cong (λ t → run t x)
    (trans (sym (complete q p)) (trans (cong query eq) (complete r w))))

  distinct : ∀ i j → ¬ (i ≡ j) → Apart (query i) (query j)
  distinct i j ne = separate {suc n} {query i} {query j}
    (_×_.proj₁ (legal i)) (_×_.proj₁ (legal j))
    (λ e → ne (injective (cong _×_.proj₁ e)))

pairs-count : ∀ n → Count Apart (Gain (Pairs n) (Pairs (suc n))) (suc n)
pairs-count n = record
  { representatives = query , (legal , distinct)
  ; number = choose
  ; separates = keep-apart }
  where open Row n

ports-scaled : ∀ n d {cost} → cost ≤ d * 1 →
  Scaled Apart d (Gain (Ports n) (Ports (suc n))) cost
ports-scaled n d {c} = _×_.proj₂ (Count.exact (ports-count n) d c)

pairs-scaled : ∀ n d {cost} → cost ≤ d * suc n →
  Scaled Apart d (Gain (Pairs n) (Pairs (suc n))) cost
pairs-scaled n d {c} = _×_.proj₂ (Count.exact (pairs-count n) d c)

-- A finite probe is enough. The verifier or user never has to hand
-- over a stream. Padding after its last digit is irrelevant.
take : Nat → Tape → List Bool
take zero x = []
take (suc n) x = x 0 ∷ take n (λ k → x (suc k))

pad : List Bool → Tape
pad [] _ = false
pad (x ∷ _) zero = x
pad (_ ∷ xs) (suc i) = pad xs i

length : List Bool → Nat
length [] = 0
length (_ ∷ xs) = suc (length xs)

size : ∀ n x → length (take n x) ≡ n
size zero x = refl
size (suc n) x = cong suc (size n (λ k → x (suc k)))

prefix : ∀ n x → Same n (pad (take n x)) x
prefix (suc n) x zero p = refl
prefix (suc n) x (suc i) (s≤s p) = prefix n (λ k → x (suc k)) i p

probe-for : Nat → Tape → Tape → List Bool
probe-for n stored x = take n (realize stored x)

result : Tape → List Bool → Tape
result stored probe = compare-at stored (pad probe)

exact-probe : ∀ n stored x → Same n (result stored (probe-for n stored x)) x
exact-probe n stored x i p =
  trans (cong (match (stored i)) (prefix n (realize stored x) i p)) (realized stored x i)

finite-apart : ∀ stored {n q r} → Pairs n q → Pairs n r → ¬ (q ≡ r) →
  Σ (List Bool) λ l → (length l ≡ n) ×
    ¬ (run q (result stored l) ≡ run r (result stored l))
finite-apart stored {n} {q} {r} a b ne with separate a b ne
... | x , f = probe-for n stored x , (size n (realize stored x) ,
  λ e → f (trans (sym (reads a _ _ p)) (trans e (reads b _ _ p))))
  where
  p = exact-probe n stored x

-- For well ordered requests, the width bound is forced by sensitivity
-- to the largest coordinate. This establishes completeness of the
-- catalogue for arbitrary old postprocessing of just these inputs.
private
  lt-or-ge : ∀ i j → (i < j) ⊎ (j ≤ i)
  lt-or-ge zero zero = inr z≤n
  lt-or-ge zero (suc _) = inl (s≤s z≤n)
  lt-or-ge (suc _) zero = inr z≤n
  lt-or-ge (suc i) (suc j) with lt-or-ge i j
  ... | inl p = inl (s≤s p)
  ... | inr p = inr (s≤s p)

needs : ∀ {n i j} → Factors n (run (i , j)) → j < n
needs {n} {i} {j} f with lt-or-ge j n
... | inl p = p
... | inr p = ⊥-elim (absurd (trans (f (λ _ → true) (zero-suffix j)
                       (λ k h → sym (yes (≤-trans h p)))) (vanish i j)))

complete : ∀ {n i j} → i ≤ j → Factors n (run (i , j)) → Pairs n (i , j)
complete h f = h , needs f

-- Both witnesses below are grounded at the given stored labels.
-- They agree on every old coordinate even when observers see every
-- old pair and are allowed additional computation on those answers.
finite-loss : ∀ n stored {q} → Gain (Pairs n) (Pairs (suc n)) q →
  Σ (List Bool) λ a → Σ (List Bool) λ b →
    (length a ≡ suc n) × (length b ≡ suc n) ×
    Same n (result stored a) (result stored b) ×
    ¬ (run q (result stored a) ≡ run q (result stored b))
finite-loss n stored {i , j} p with edge p
... | refl =
  a , b , (size _ (realize stored ones) , size _ (realize stored cut) ,
           agree , λ e → absurd (trans (sym (reads available _ _ u))
                            (trans e (trans (reads available _ _ v) (vanish i n)))))
  where
  ones : Tape
  ones _ = true
  cut = zero-suffix n
  a = probe-for (suc n) stored ones
  b = probe-for (suc n) stored cut
  u = exact-probe (suc n) stored ones
  v = exact-probe (suc n) stored cut
  available : Pairs (suc n) (i , n)
  available = _×_.proj₁ p

  agree : Same n (result stored a) (result stored b)
  agree k h = trans (u k step) (trans (sym (yes h)) (sym (v k step)))
    where
    step : k < suc n
    step = ≤-trans h (up n)
      where
      up : ∀ m → m ≤ suc m
      up zero = z≤n
      up (suc m) = s≤s (up m)

-- Equality of programs on all length-n experiments for a single fixed
-- register determines the canonical request. These are comparisons of
-- responses on every probe, with no equality axiom for functions.
Equivalent : Nat → Tape → Test → Test → Set
Equivalent n stored q r = ∀ probe → length probe ≡ n →
  run q (result stored probe) ≡ run r (result stored probe)

same-code : ∀ {n stored q r} → q ≡ r → Equivalent n stored q r
same-code refl _ _ = refl

reflect-code : ∀ {n stored q r} → Pairs n q → Pairs n r →
               Equivalent n stored q r → q ≡ r
reflect-code {n} {stored} {i , j} {k , l} a b h = equal (order i k) (order j l)
  where
  impossible : Apart (i , j) (k , l) → ⊥
  impossible (x , ne) = ne (trans (sym (reads a _ _ r))
    (trans (h _ (size n (realize stored x))) (reads b _ _ r)))
    where r = exact-probe n stored x

  equal : (i < k) ⊎ (i ≡ k) ⊎ (k < i) → (j < l) ⊎ (j ≡ l) ⊎ (l < j) → (i , j) ≡ (k , l)
  equal (inr (inl refl)) (inr (inl refl)) = refl
  equal (inl p) _ = ⊥-elim (impossible (low (_×_.proj₁ a) (_×_.proj₁ b) p))
  equal (inr (inr p)) _ = ⊥-elim (impossible (swap (low (_×_.proj₁ b) (_×_.proj₁ a) p)))
  equal _ (inl p) = ⊥-elim (impossible (high (_×_.proj₁ a) (_×_.proj₁ b) p))
  equal _ (inr (inr p)) = ⊥-elim (impossible (swap (high (_×_.proj₁ b) (_×_.proj₁ a) p)))
