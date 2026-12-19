{-# OPTIONS --safe --without-K #-}

module RecordGeometry.PartnerBudget where

-- One public yes/no comparison across several fresh, independent
-- commitments. No assumption of a separate message per participant.
open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import LawV2.SelfContainmentGenerativity
  using (_×_; _,_; _⊎_; inl; inr; ¬_; _≤_; _<_; z≤n; s≤s; ≤-trans; ≤-refl
        ; Fin; fzero; fsuc; fsuc-inj; cong; trans; sym; subst)
open import Wall1.FlatCapacity using (power; encode)
open import Agda.Builtin.List using ([])
open import RecordGeometry.InternalLine using (cut)
import RecordGeometry.ReturnCost as R
open import LawV2.SelfContainmentGenerativity using (⊥; ⊥-elim)
open import LawV2.WeakeningMarginalProvenance using (fin-sum-to; fin-sum-from; fin-sum-from-to)

private
  variable m n a b c d h k : Nat

  eq? : ∀ (x y : Fin n) → (x ≡ y) ⊎ ¬ (x ≡ y)
  eq? fzero fzero = inl refl
  eq? fzero (fsuc _) = inr (λ ())
  eq? (fsuc _) fzero = inr (λ ())
  eq? (fsuc x) (fsuc y) with eq? x y
  ... | inl refl = inl refl
  ... | inr no = inr (λ e → no (fsuc-inj e))

  search : (P : Fin n → Set) → (∀ i → P i ⊎ ¬ P i) →
           Σ (Fin n) P ⊎ ¬ (Σ (Fin n) P)
  search {zero} P dec = inr λ { (() , _) }
  search {suc n} P dec with dec fzero
  ... | inl ok = inl (fzero , ok)
  ... | inr bad with search (λ i → P (fsuc i)) (λ i → dec (fsuc i))
  ...   | inl (j , ok) = inl (fsuc j , ok)
  ...   | inr no = inr λ { (fzero , p) → bad p ; (fsuc i , p) → no (i , p) }

-- A transcript separates the two sides. If both matching inputs
-- induce the same transcript, crossing their two halves does too.
-- This rectangle property is proved for deterministic protocols in
-- the accompanying note. The receiver still knows its own input.
record Agreement (m b : Nat) : Set where
  Inputs = Fin (power m)
  Wire = Fin (power b)
  field
    send : Inputs → Inputs → Wire
    box : ∀ x y → send x x ≡ send y y → send x y ≡ send y y
    answer : Inputs → Wire → Bool
    yes : ∀ y → answer y (send y y) ≡ true
    exact : ∀ x y → answer y (send x y) ≡ true → x ≡ y

  unique : ∀ x y → send x x ≡ send y y → x ≡ y
  unique x y e = exact x y (trans (cong (answer y) (box x y e)) (yes y))

  decode : Wire → Inputs
  decode t with search (λ i → send i i ≡ t) (λ i → eq? (send i i) t)
  ... | inl (i , _) = i
  ... | inr no = encode m []

  recovers : ∀ x → decode (send x x) ≡ x
  recovers x with search (λ i → send i i ≡ send x x)
                         (λ i → eq? (send i i) (send x x))
  ... | inl (i , e) = unique i x e
  ... | inr no with no (x , refl)
  ...   | ()

  capacity : m ≤ b
  capacity = cut m b (λ x → send x x) decode recovers

-- A deterministic protocol may change speakers adaptively. At a
-- node only the selected speaker's input and the public transcript
-- are available to choose the next bit. Include all timing channels.
module Binary (width : Nat) where
  Input = Fin (power width)
  Wire = λ n → Fin (power n)

  data Protocol : Nat → Set where
    stop : Protocol zero
    askL askR : ∀ {n} → (Input → Bool) → (Bool → Protocol n) → Protocol (suc n)

  pair : ∀ {n} → Bool → Wire n → Wire (suc n)
  pair {n} false x = fin-sum-to {power n} {power n} (inl x)
  pair {n} true x = fin-sum-to {power n} {power n} (inr x)

  split : ∀ n → Wire (suc n) → Bool × Wire n
  split n t with fin-sum-from {power n} {power n} t
  ... | inl x = false , x
  ... | inr x = true , x

  undo : ∀ n b (x : Wire n) → split n (pair {n} b x) ≡ (b , x)
  undo n false x rewrite fin-sum-from-to {power n} {power n} (inl x) = refl
  undo n true x rewrite fin-sum-from-to {power n} {power n} (inr x) = refl

  parts : ∀ n {i j} {x y : Wire n} → pair {n} i x ≡ pair {n} j y →
          (i ≡ j) × (x ≡ y)
  parts n {i} {j} {x} {y} e =
    cong _×_.proj₁ p , cong _×_.proj₂ p
    where
    p = trans (sym (undo n i x)) (trans (cong (split n) e) (undo n j y))

  run : ∀ {n} → Protocol n → Input → Input → Wire n
  run stop x y = fzero
  run (askL {n} f next) x y = pair {n} (f x) (run (next (f x)) x y)
  run (askR {n} f next) x y = pair {n} (f y) (run (next (f y)) x y)

  box : ∀ {n} (p : Protocol n) x y → run p x x ≡ run p y y → run p x y ≡ run p y y
  box stop x y e = refl
  box (askL {n} f next) x y e with f x | f y | parts n {f x} {f y}
    {run (next (f x)) x x} {run (next (f y)) y y} e
  ... | i | .i | refl , q = cong (pair {n} i) (box (next i) x y q)
  box (askR {n} f next) x y e with f x | f y | parts n {f x} {f y}
    {run (next (f x)) x x} {run (next (f y)) y y} e
  ... | i | .i | refl , q = cong (pair {n} i) (box (next i) x y q)

  witness : ∀ {n} (p : Protocol n) (check : Input → Wire n → Bool) →
            (∀ y → check y (run p y y) ≡ true) →
            (∀ x y → check y (run p x y) ≡ true → x ≡ y) → Agreement width n
  witness p check accept sound = record
    { send = run p ; box = box p ; answer = check ; yes = accept ; exact = sound }

private
  assoc : ∀ a b c → (a + b) + c ≡ a + (b + c)
  assoc zero b c = refl
  assoc (suc a) b c = cong suc (assoc a b c)

  shift : ∀ a b → a + suc b ≡ suc (a + b)
  shift zero b = refl
  shift (suc a) b = cong suc (shift a b)

  unit : ∀ a → a + zero ≡ a
  unit zero = refl
  unit (suc a) = cong suc (unit a)

  commute : ∀ a b → a + b ≡ b + a
  commute zero b = sym (unit b)
  commute (suc a) b = trans (cong suc (commute a b)) (sym (shift b a))

  swap : ∀ a b c → a + (b + c) ≡ b + (a + c)
  swap a b c = trans (sym (assoc a b c))
    (trans (cong (_+ c) (commute a b)) (assoc b a c))

  distrib : ∀ a b k → (a + b) * k ≡ a * k + b * k
  distrib zero b k = refl
  distrib (suc a) b k = trans (cong (k +_) (distrib a b k)) (sym (assoc k (a * k) (b * k)))

  more : ∀ a b → a * suc b ≡ a + a * b
  more zero b = refl
  more (suc a) b = cong suc (trans (cong (b +_) (more a b)) (swap b a (a * b)))

  nil : ∀ i → i * 0 ≡ 0
  nil zero = refl
  nil (suc i) = nil i

  price : ∀ C d a → (C * d + d) * a ≡ d * (suc C * a)
  price C zero a rewrite nil C = refl
  price C (suc d) a rewrite more C d | shift (C + C * d) d
                          | assoc C (C * d) d | distrib (suc C) (C * d + d) a
                          | price C d a = refl

  inc : ∀ i → i ≤ suc i
  inc zero = z≤n
  inc (suc i) = s≤s (inc i)

  plus : a ≤ b → c ≤ d → a + c ≤ b + d
  plus {b = zero} z≤n q = q
  plus {b = suc b} z≤n q = ≤-trans (plus {b = b} z≤n q) (inc _)
  plus (s≤s p) q = s≤s (plus p q)

  left : a ≤ b → ∀ n → a * n ≤ b * n
  left z≤n n = z≤n
  left (s≤s p) n = plus ≤-refl (left p n)

  right : ∀ n → a ≤ b → n * a ≤ n * b
  right zero p = z≤n
  right (suc n) p = plus p (right n p)

  cancel : ∀ k → k + a ≤ k + b → a ≤ b
  cancel zero p = p
  cancel (suc k) (s≤s p) = cancel k p

  isolate : ∀ d k m b → k < m → d * m ≤ d * k + b → d ≤ b
  isolate d k m b gap cap = cancel (d * k) (subst (_≤ (d * k + b))
    (trans (more d k) (commute d (d * k))) (≤-trans (right d gap) cap))

-- Every distance layer either separates the data and pays for its
-- transcript, or uses one of h exceptions near the origin. Each
-- transcript's charge must come from distinct slots in the ledger.
data Layers (m : Nat) : Nat → Nat → Nat → Set where
  end : Layers m h 0 b
  local : Layers m h d b → Layers m (suc h) (suc d) b
  cross : Agreement m k → Layers m h d b → Layers m h (suc d) (k + b)

traffic : Layers m h d b → d * m ≤ b + h * m
traffic end = z≤n
traffic {m} (local {h} {d} {b} e) =
  subst (m + d * m ≤_) (swap m b (h * m)) (plus ≤-refl (traffic e))
traffic {m} (cross {k = k} {h = h} {d = d} {b = b} test e) =
  subst (m + d * m ≤_) (sym (assoc k b (h * m))) (plus (Agreement.capacity test) (traffic e))

-- One standing obligation. A finite setup allowance S pays once.
-- Each new pair of independently variable bits earns at most B
-- further slots, even if many tests are batched into one verdict.
private
  order : ∀ a b → (a ≤ b) ⊎ (suc b ≤ a)
  order zero b = inl z≤n
  order (suc a) zero = inr (s≤s z≤n)
  order (suc a) (suc b) with order a b
  ... | inl x = inl (s≤s x)
  ... | inr y = inr (s≤s y)

  too-many : ∀ {i} → suc i ≤ i → ⊥
  too-many (s≤s p) = too-many p

standing : ∀ S B h d →
  (∀ m → Σ Nat (λ bill → (bill ≤ B * m + S) × Layers m h d bill)) →
  d ≤ B + h
standing S B h d pay with order d (B + h)
... | inl good = good
... | inr far with pay (suc S)
...   | bill , cap , evidence = ⊥-elim (too-many (cancel ((B + h) * width) no))
  where
  width = suc S
  rearrange : (B * width + S) + h * width ≡ (B + h) * width + S
  rearrange = trans (assoc (B * width) S (h * width))
    (trans (cong (B * width +_) (commute S (h * width)))
      (trans (sym (assoc (B * width) (h * width) S))
             (cong (_+ S) (sym (distrib B h width)))))
  no : (B + h) * width + width ≤ (B + h) * width + S
  no = subst (_≤ (B + h) * width + S) (commute width ((B + h) * width))
    (≤-trans (left far width)
             (subst (d * width ≤_) rearrange (≤-trans (traffic evidence) (plus cap ≤-refl))))

-- The cap is per group of participants without outside income.
-- B may include any fixed startup fee and the chosen panel's fees.
-- Only A must be fixed independently of the number m of partners.
module Service {Site Port : Set} (go : Site → Port → Site)
               (o : Site) (distance : Site → Nat) where
  open R.Test go o distance hiding (end)
  finish = R.Test.end go o distance

  module Account (Balanced : Word → Set)
                 (geodesic : ∀ x → Σ Word (λ v → (finish v ≡ x) × (size v ≡ distance x)))
                 (lower : ∀ u → distance (finish u) ≤ size u)
                 (C : Nat)
                 (close : ∀ w → Balanced w → ∀ v → finish v ≡ finish w →
                          Σ Word (λ u → (finish u ≡ o) × Balanced (u then v)
                                         × (size u ≤ C * size v)))
                 (m h A B : Nat) where
    open Price Balanced geodesic lower C close using (short)

    Budget = ∀ w → Balanced w →
      Σ Nat (λ b → (b ≤ size w * A + B) × Layers m h (distance (finish w)) b)

    bound : Budget → (suc C * A) < m → ∀ w → Balanced w →
            distance (finish w) ≤ B + h * m
    bound pay gap w ok with short w ok
    ... | t , e , valid , len with pay t valid
    ...   | b , cap , layers = isolate radius (suc C * A) m (B + h * m) gap
          (subst (radius * m ≤_) (cong (_+ (B + h * m)) (price C radius A))
            (≤-trans (subst (radius * m ≤_) (assoc (size t * A) B (h * m)) cost)
                     (plus (left len A) ≤-refl)))
      where
      radius = distance (finish w)
      cost : radius * m ≤ (size t * A + B) + h * m
      cost = subst (λ x → distance x * m ≤ (size t * A + B) + h * m) e
          (≤-trans (traffic layers) (plus cap ≤-refl))
