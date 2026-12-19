{-# OPTIONS --safe --without-K #-}

-- Signed walks present both balls. A point is a walk modulo endpoint
-- equality. Reflection for one extra edge identifies the induced graphs.
module RecordGeometry.CyclicBall where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import LawV2.SelfContainmentGenerativity
  using (_×_; _,_; _≤_; _<_; z≤n; s≤s; ≤-trans; ≤-refl; ⊥; ⊥-elim
        ; Fin; fzero; fsuc; cong; sym; trans)

private
  variable a b c d m n : Nat

  up : ∀ n → n ≤ suc n
  up zero = z≤n
  up (suc n) = s≤s (up n)

  add : a ≤ b → c ≤ d → a + c ≤ b + d
  add {b = zero} z≤n q = q
  add {b = suc n} z≤n q = ≤-trans (add {b = n} z≤n q) (up _)
  add (s≤s p) q = s≤s (add p q)

  void : suc n ≤ n → ⊥
  void (s≤s p) = void p

  cancel : ∀ n → n + a ≡ n + b → a ≡ b
  cancel zero p = p
  cancel (suc n) p = cancel n (cong pred p)
    where
    pred : Nat → Nat
    pred zero = zero
    pred (suc i) = i

  shift : ∀ a b → a + suc b ≡ suc (a + b)
  shift zero b = refl
  shift (suc a) b = cong suc (shift a b)

  swap : ∀ a b c → a + (b + c) ≡ b + (a + c)
  swap zero b c = refl
  swap (suc a) b c rewrite swap a b c | shift b (a + c) = refl

  unit : ∀ a → a + 0 ≡ a
  unit zero = refl
  unit (suc a) = cong suc (unit a)

  lower : ∀ a b → a ≤ a + b
  lower zero b = z≤n
  lower (suc a) b = s≤s (lower a b)

module Base (L : Nat) where
  private
    impossible : ∀ a b x → a < L → a + 0 ≡ b + (L + x) → ⊥
    impossible a b x small e = void (≤-trans small big)
      where
      eq = trans (sym (unit a)) (trans e (swap b L x))
      big : L ≤ a
      big rewrite eq = lower L (b + x)

    peel : ∀ a b x y → a < L → b < L →
           a + x * L ≡ b + y * L → (a ≡ b) × (x ≡ y)
    peel a b zero zero p q e = trans (sym (unit a)) (trans e (unit b)) , refl
    peel a b zero (suc y) p q e = ⊥-elim (impossible a b (y * L) p e)
    peel a b (suc x) zero p q e = ⊥-elim (impossible b a (x * L) q (sym e))
    peel a b (suc x) (suc y) p q e with peel a b x y p q
      (cancel L (trans (sym (swap a L (x * L))) (trans e (swap b L (y * L)))))
    ... | h , t = h , cong suc t

  -- The arbitrary high digit adds a multiple of L^n.
  pack : ∀ n → (Fin n → Nat) → Nat → Nat
  pack zero v high = high
  pack (suc n) v high = v fzero + pack n (λ i → v (fsuc i)) high * L

  decode : ∀ n (v w : Fin n → Nat) x y →
           (∀ i → v i < L) → (∀ i → w i < L) →
           pack n v x ≡ pack n w y → ∀ i → v i ≡ w i
  decode zero v w x y p q e ()
  decode (suc n) v w x y p q e i with peel (v fzero) (w fzero)
    (pack n (λ j → v (fsuc j)) x) (pack n (λ j → w (fsuc j)) y)
    (p fzero) (q fzero) e
  ... | h , t with i
  ...   | fzero = h
  ...   | fsuc j = decode n (λ k → v (fsuc k)) (λ k → w (fsuc k)) x y
                    (λ k → p (fsuc k)) (λ k → q (fsuc k)) t j

  encode : ∀ n (v w : Fin n → Nat) → (∀ i → v i ≡ w i) →
           pack n v 0 ≡ pack n w 0
  encode zero v w same = refl
  encode (suc n) v w same rewrite same fzero
    | encode n (λ i → v (fsuc i)) (λ i → w (fsuc i)) (λ i → same (fsuc i)) = refl

  -- Choose any subset of the other three axes, keeping the unit shift.
  module Menu (Allowed : Fin 4 → Set) (one : Allowed fzero) where
    data Step : Set where
      step : (i : Fin 4) → Allowed i → Bool → Step

    data Walk : Nat → Set where
      stop : Walk 0
      go : ∀ {n} → Step → Walk n → Walk (suc n)

    hit : ∀ {n} → Fin n → Fin n → Bool
    hit fzero fzero = true
    hit fzero (fsuc j) = false
    hit (fsuc i) fzero = false
    hit (fsuc i) (fsuc j) = hit i j

    matches : Bool → Bool → Bool → Bool
    matches true true h = h
    matches false false h = h
    matches _ _ _ = false

    bump : Bool → Nat → Nat
    bump true = suc
    bump false x = x

    count : Bool → Walk n → Fin 4 → Nat
    count b stop i = 0
    count b (go (step j _ s) w) i = bump (matches b s (hit i j)) (count b w i)

    bounded : ∀ b (w : Walk n) i → count b w i ≤ n
    bounded b stop i = z≤n
    bounded {suc n} b (go (step j _ s) w) i with matches b s (hit i j)
    ... | true = s≤s (bounded b w i)
    ... | false = ≤-trans (bounded b w i) (up n)

    -- Compare u+ and v- against v+ and u- without integer subtraction.
    left right : Walk m → Walk n → Fin 4 → Nat
    left u v i = count true u i + count false v i
    right u v i = count false u i + count true v i

    Grid Cycle : Walk m → Walk n → Set
    Grid u v = ∀ i → left u v i ≡ right u v i
    Cycle u v = Σ Nat (λ x → Σ Nat (λ y → pack 4 (left u v) x ≡ pack 4 (right u v) y))

    project : (u : Walk m) (v : Walk n) → Grid u v → Cycle u v
    project u v e = 0 , 0 , encode 4 (left u v) (right u v) e

    reflect : (u : Walk m) (v : Walk n) → (m + n) < L → Cycle u v → Grid u v
    reflect u v small (x , y , e) = decode 4 (left u v) (right u v) x y
      (λ i → ≤-trans (s≤s (add (bounded true u i) (bounded false v i))) small)
      (λ i → ≤-trans (s≤s (add (bounded false u i) (bounded true v i))) small) e

    module Ball (R : Nat) (gap : suc (R + R) < L) where
      vertices : (u : Walk m) (v : Walk n) → m ≤ R → n ≤ R → Cycle u v → Grid u v
      vertices u v p q = reflect u v
        (≤-trans (s≤s (add p q)) (≤-trans (up _) gap))

      edges : (s : Step) (u : Walk m) (v : Walk n) → m ≤ R → n ≤ R →
              Cycle (go s u) v → Grid (go s u) v
      edges s u v p q = reflect (go s u) v (≤-trans (s≤s (s≤s (add p q))) gap)

    units : ∀ n → Walk n
    units zero = stop
    units (suc n) = go (step fzero one true) (units n)

    pos : ∀ n → count true (units n) fzero ≡ n
    pos zero = refl
    pos (suc n) = cong suc (pos n)

    other : ∀ n i → count true (units n) (fsuc i) ≡ 0
    other zero i = refl
    other (suc n) i = other n i

    neg : ∀ n i → count false (units n) i ≡ 0
    neg zero i = refl
    neg (suc n) i = neg n i

    -- Every natural representative, in particular every residue < L^4.
    connected : ∀ n → Σ (Walk n) (λ u →
      (pack 4 (count true u) 0 ≡ n) × (pack 4 (count false u) 0 ≡ 0))
    connected n = units n , positive , negative
      where
      positive : pack 4 (count true (units n)) 0 ≡ n
      positive rewrite pos n | other n fzero | other n (fsuc fzero)
                       | other n (fsuc (fsuc fzero)) = unit n
      negative : pack 4 (count false (units n)) 0 ≡ 0
      negative rewrite neg n fzero | neg n (fsuc fzero) | neg n (fsuc (fsuc fzero))
                       | neg n (fsuc (fsuc (fsuc fzero))) = refl
