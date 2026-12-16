{-# OPTIONS --safe --without-K #-}

module Wall1.OrbitControl where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import LawV2.SelfContainmentGenerativity
  using (⊤; tt; ¬_; _×_; _,_; cong; sym; trans; Fin; fzero; fsuc;
         Injective; fin-inj-le; _≤_; s≤s; Iso)
open _×_ using (proj₁; proj₂)
open import Wall1.RetainSeal using (module Archived)
open import Wall1.RetainFour using (Word; stop; prior; add)
open import Wall1.OrbitDebt using (Input; at; answer; Triple; bits; save; sample;
    rotate; invert; module Dynamics; eval; compile; correct)
open import Wall1.OriginCallback using (Delayed)

-- Extra permission: one command can be gated on any ONE read-only
-- input bit.  The bits are independent of each other and of the target.
-- No general conditional, inverse primitive or test on the target.
Env : Nat → Set
Env zero = ⊤
Env (suc n) = Bool × Env n

lookup : ∀ {n} → Fin n → Env n → Bool
lookup fzero    (b , _) = b
lookup (fsuc j) (_ , x) = lookup j x

infixr 4 _then_
data Program (n : Nat) : Set where
  idle Q G : Program n
  gate : Fin n → Program n
  _then_ : Program n → Program n → Program n

-- Once the bits arrive, execution is an ordinary old word with a
-- supplied suffix.  The same environment passes through every call.
specialize : ∀ {n} → Program n → Env n → Word → Word
specialize idle x w = w
specialize Q x w = prior w
specialize G x w = add w
specialize (gate j) x w with lookup j x
... | false = w
... | true = add w
specialize (p then r) x w = specialize p x (specialize r x w)

turn : Bool → Triple → Triple
turn false t = t
turn true  t = rotate t

act : ∀ {n} → Program n → Env n → Triple → Triple
act idle x t = t
act Q x t = invert t
act G x t = rotate t
act (gate j) x t = turn (lookup j x) t
act (p then r) x t = act r x (act p x t)

private
  execute : ∀ {n} (p : Program n) x i → Σ Input λ k →
    (∀ w → answer i (specialize p x w) ≡ answer k w) ×
    (save k ≡ act p x (save i))
  execute idle x i = i , (λ _ → refl) , refl
  execute Q x (at g ok z) = at g ok (Archived.forward Archived.q z) ,
    (λ _ → refl) , Dynamics.prior-step g ok z
  execute G x (at g ok z) = at g ok (Iso.to g z) ,
    (λ _ → refl) , Dynamics.next g ok z
  execute (gate j) x i with lookup j x
  ... | false = execute idle x i
  ... | true = execute G x i
  execute (p then r) x i with execute p x i
  ... | j , f , a with execute r x j
  ... | k , h , b = k , (λ w → trans (f _) (h w)) , trans b (cong (act r x) a)

sound : ∀ {n} (p : Program n) x i w →
        answer i (specialize p x w) ≡ eval (compile w) (act p x (save i))
sound p x i w with execute p x i
... | j , f , a = trans (f w) (trans (sym (correct j w)) (cong (eval (compile w)) a))

toggle : Bool → Triple → Triple
toggle false t = t
toggle true  t = invert t

-- If p implements q^a, this word implements q^(b AND a).  In the
-- middle, the commutator of g^b and q^a flips 101 when both fire,
-- and otherwise acts trivially.  The outer rotations take 101 to 011.
mask : ∀ {n} → Fin n → Program n → Program n
mask j p = G then G then p then gate j then gate j then p then gate j then G

private
  choose : {A : Set} → Bool → A → A → A
  choose false a _ = a
  choose true  _ b = b

  twice : ∀ t → invert (invert t) ≡ t
  twice (bits _ false false) = refl
  twice (bits _ false true)  = refl
  twice (bits _ true false)  = refl
  twice (bits _ true true)   = refl

  commute : ∀ b a t →
    rotate (turn b (toggle a (turn b (turn b (toggle a (rotate (rotate t)))))))
      ≡ toggle (choose b false a) t
  commute false a t = cong rotate (cancel a (rotate (rotate t)))
    where
    cancel : ∀ b u → toggle b (toggle b u) ≡ u
    cancel false _ = refl
    cancel true  u = twice u
  commute true false _ = refl
  commute true true (bits false _ _) = refl
  commute true true (bits true  _ _) = refl

  Works : ∀ {n} → Program n → Env n → Bool → Set
  Works p x a = ∀ t → act p x t ≡ toggle a t

  product : ∀ {n} {p : Program n} {x a} j → Works p x a →
            Works (mask j p) x (choose (lookup j x) false a)
  product {x = x} {a} j h t rewrite h (rotate (rotate t))
    | h (turn (lookup j x) (turn (lookup j x) (toggle a (rotate (rotate t))))) =
      commute (lookup j x) a t

  -- p XOR (b AND (p XOR r)) is the two-branch selection.
  branch : ∀ {n} → Fin n → Program n → Program n → Program n
  branch j p r = p then mask j (p then r)

  selects : ∀ {n} (p r : Program n) x a b j → Works p x a → Works r x b →
            Works (branch j p r) x (choose (lookup j x) a b)
  selects p r x a b j f h t =
    trans (product {p = p then r} {x = x} {a = sum a b} j both (act p x t))
      (trans (cong (toggle (choose (lookup j x) false (sum a b))) (f t))
        (law (lookup j x) a b))
    where
    sum : Bool → Bool → Bool
    sum false y = y
    sum true false = true
    sum true true = false

    plus : ∀ c d u → toggle d (toggle c u) ≡ toggle (sum c d) u
    plus false _ _ = refl
    plus true false _ = refl
    plus true true u = twice u

    both : Works (p then r) x (sum a b)
    both u = trans (h _) (trans (cong (toggle b) (f u)) (plus a b u))

    law : ∀ z c d → toggle (choose z false (sum c d)) (toggle c t) ≡ toggle (choose z c d) t
    law false _ _ = refl
    law true false _ = refl
    law true true false = twice t
    law true true true = refl

-- External truth tables with exactly one Boolean leaf per input.
-- Table equality needs no function extensionality.
data Table : Nat → Set where
  leaf : Bool → Table zero
  node : ∀ {n} → Table n → Table n → Table (suc n)

value : ∀ {n} → Table n → Env n → Bool
value (leaf b) _ = b
value (node l r) (b , x) = choose b (value l x) (value r x)

tabulate : ∀ {n} → (Env n → Bool) → Table n
tabulate {zero} f = leaf (f tt)
tabulate {suc n} f = node (tabulate (λ x → f (false , x))) (tabulate (λ x → f (true , x)))

computes : ∀ {n} (f : Env n → Bool) x → value (tabulate f) x ≡ f x
computes {zero} f tt = refl
computes {suc n} f (false , x) = computes (λ u → f (false , u)) x
computes {suc n} f (true  , x) = computes (λ u → f (true  , u)) x

private
  rebuild : ∀ {n} (t : Table n) (f : Env n → Bool) →
            (∀ x → f x ≡ value t x) → tabulate f ≡ t
  rebuild (leaf _) f h = cong leaf (h tt)
  rebuild (node l r) f h
    rewrite rebuild l (λ x → f (false , x)) (λ x → h (false , x))
          | rebuild r (λ x → f (true  , x)) (λ x → h (true  , x)) = refl

  -- Map each remaining variable to a port of the original register.
  pull : ∀ {n m} → (Fin n → Fin m) → Env m → Env n
  pull {zero} ρ x = tt
  pull {suc _} ρ x = lookup (ρ fzero) x , pull (λ j → ρ (fsuc j)) x

  same : ∀ {n m} (x : Env n) (ρ : Fin n → Fin m) y →
         (∀ j → lookup (ρ j) y ≡ lookup j x) → pull ρ y ≡ x
  same {zero} tt _ _ _ = refl
  same {suc n} (b , x) ρ y h
    rewrite h fzero | same x (λ j → ρ (fsuc j)) y (λ j → h (fsuc j)) = refl

  build : ∀ {n m} → Table n → (Fin n → Fin m) → Program m
  build (leaf false) ρ = idle
  build (leaf true)  ρ = Q
  build (node l r) ρ = branch (ρ fzero) (build l σ) (build r σ)
    where σ = λ j → ρ (fsuc j)

  builds : ∀ {n m} (t : Table n) (ρ : Fin n → Fin m) x →
           Works (build t ρ) x (value t (pull ρ x))
  builds (leaf false) _ _ _ = refl
  builds (leaf true)  _ _ _ = refl
  builds (node l r) ρ x = selects (build l σ) (build r σ) x _ _ (ρ fzero)
    (builds l σ x) (builds r σ x)
    where σ = λ j → ρ (fsuc j)

realize : ∀ {n} → Table n → Program n
realize t = build t (λ j → j)

realizes : ∀ {n} (t : Table n) x u → act (realize t) x u ≡ toggle (value t x) u
realizes t x u = trans (builds t (λ j → j) x u)
  (cong (λ y → toggle (value t y) u) (same x (λ j → j) x (λ _ → refl)))

universal : ∀ {n} (f : Env n → Bool) x u →
  act (realize (tabulate f)) x u ≡ toggle (f x) u
universal f x u = trans (realizes (tabulate f) x u)
  (cong (λ b → toggle b u) (computes f x))

-- Only the sender sees the program.  The later question supplies
-- the bits and the target, and asks for a single old reading after G.
request : ∀ {n} → Program n → Env n × Input → Bool
request p (x , i) = answer i (specialize p x (add stop))

-- Sharp bound for the synthesized conditional flips.  This subfamily
-- supplies a lower bound for protocols covering ALL programs as well.
Service : Nat → Set → Set
Service n C = Delayed (λ (t : Table n) → request (realize t)) C

restrict : ∀ {n C} → Delayed (request {n}) C → Service n C
restrict d = record
  { send = λ t → send (realize t) ; run = run ; law = λ t → law (realize t) }
  where open Delayed d

reading : ∀ {n} (t : Table n) x i →
  request (realize t) (x , i) ≡ Triple.b (toggle (value t x) (save i))
reading t x i = trans (sound (realize t) x i (add stop))
  (cong Triple.b (realizes t x (save i)))

table-service : ∀ n → Service n (Table n)
table-service n = record
  { send = λ t → t
  ; run = λ t z → Triple.b (toggle (value t (proj₁ z)) (save (proj₂ z)))
  ; law = λ t z → sym (reading t (proj₁ z) (proj₂ z)) }

probe : Input
probe = sample (bits false false false)

observed : ∀ {n} (t : Table n) x → request (realize t) (x , probe) ≡ value t x
observed t x = trans (reading t x probe) (bit (value t x))
  where
  bit : ∀ a → Triple.b (toggle a (save probe)) ≡ a
  bit false = refl
  bit true  = refl

module Lower {n C} (d : Service n C) where
  open Delayed d

  -- External parameter abstraction at this arity.  Coverage now
  -- follows from explicit programs.  Code uniqueness is conditional,
  -- since extra tags invisible to the probe may have been retained.
  evaluate : C → Env n → Bool
  evaluate c x = run c (x , probe)

  curry : ∀ {H : Set} → (H → Env n → Bool) → H → C
  curry f z = send (tabulate (f z))

  beta : ∀ {H : Set} (f : H → Env n → Bool) z x →
         evaluate (curry f z) x ≡ f z x
  beta f z x = trans (law _ (x , probe))
    (trans (observed (tabulate (f z)) x) (computes (f z) x))

  natural : ∀ {H K : Set} (f : H → Env n → Bool) (s : K → H) z →
            curry (λ y → f (s y)) z ≡ curry f (s z)
  natural _ _ _ = refl

  Separated : Set
  Separated = ∀ a b → (∀ x → evaluate a x ≡ evaluate b x) → a ≡ b

  unique : Separated → ∀ {H : Set} (f : H → Env n → Bool) (m : H → C) →
           (∀ z x → evaluate (m z) x ≡ f z x) → ∀ z → m z ≡ curry f z
  unique sep f m ok z = sep _ _ (λ x → trans (ok z x) (sym (beta f z x)))

  unpack : C → Table n
  unpack c = tabulate (evaluate c)

  retract : ∀ t → unpack (send t) ≡ t
  retract t = rebuild t _ (λ x → trans (law t (x , probe)) (observed t x))

  injective : Injective send
  injective {t} {u} p = trans (sym (retract t)) (trans (cong unpack p) (retract u))

table-separated : ∀ n → Lower.Separated (table-service n)
table-separated n a b h = trans (sym (Lower.retract (table-service n) a))
  (rebuild b _ (λ x → trans (h x)
    (trans (Delayed.law (table-service n) b (x , probe)) (observed b x))))

-- A small explicit injection is enough for the unbounded conclusion.
-- No common evaluator or coherence across arities is needed.
private
  point : ∀ {n} → Fin (suc n) → Table n
  point {zero} fzero = leaf false
  point {suc n} fzero = node (tabulate (λ _ → true)) (tabulate (λ _ → false))
  point {suc n} (fsuc j) = node (tabulate (λ _ → false)) (point j)

  apart : ∀ {n} → ¬ (tabulate {n} (λ _ → true) ≡ tabulate (λ _ → false))
  apart {zero} ()
  apart {suc n} e = apart {n} (cong (λ { (node l _) → l }) e)

  distinct : ∀ {n} → Injective (point {n})
  distinct {zero} {fzero} {fzero} _ = refl
  distinct {suc n} {fzero} {fzero} _ = refl
  distinct {suc n} {fzero} {fsuc j} e with apart {n} (cong (λ { (node l _) → l }) e)
  ... | ()
  distinct {suc n} {fsuc i} {fzero} e with apart {n} (cong (λ { (node l _) → l }) (sym e))
  ... | ()
  distinct {suc n} {fsuc i} {fsuc j} e =
    cong fsuc (distinct {n} {i} {j} (cong (λ { (node _ r) → r }) e))

  impossible : ∀ n → ¬ (suc n ≤ n)
  impossible zero ()
  impossible (suc n) (s≤s p) = impossible n p

no-fixed-store : ∀ {n C} (pack : C → Fin n) → Injective pack → ¬ Service n C
no-fixed-store {n} pack mono d = impossible n
  (fin-inj-le (λ j → pack (Delayed.send d (point j)))
    (λ e → distinct (Lower.injective d (mono e))))
