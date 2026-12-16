{-# OPTIONS --safe --without-K #-}

module Wall1.OrbitProfiles where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; suc) renaming (zero to nil)
open import LawV2.SelfContainmentGenerativity
  using (tt; _×_; _,_; Fin; fzero; fsuc; cong; trans; sym)
open import Wall1.TwoPins using (flip)
open import Wall1.RetainFour using (Command; module Rule; add; stop)
import Wall1.OrbitHistory as History
open import Wall1.OrbitHistory using (xor)
open import Wall1.OrbitDebt using (Triple; bits; rotate; invert; Rotation; zero; one; two; Input; at; save)
open import Wall1.OrbitControl using
  (Env; lookup; Program; idle; Q; G; gate; _then_; turn; act; toggle; realize; tabulate; universal;
   request; sound)

-- OrbitVariables realizes gate j by g g X_j with X_j in {g,g²}.
-- A binding is fixed for the whole program. All occurrences of the
-- same port see the same bit. No branching on the triple is available.

-- One coefficient per port and a constant, all modulo three.
data Affine : Nat → Set where
  bias : Rotation → Affine nil
  coeff : ∀ {n} → Rotation → Affine n → Affine (suc n)

private
  inc : Rotation → Rotation
  inc zero = one
  inc one = two
  inc two = zero

  plus : Rotation → Rotation → Rotation
  plus zero a = a
  plus one a = inc a
  plus two a = inc (inc a)

  term : Rotation → Bool → Rotation → Rotation
  term _ false a = a
  term r true  a = plus r a

phase : ∀ {n} → Affine n → Env n → Rotation
phase (bias r) tt = r
phase (coeff r k) (b , x) = term r b (phase k x)

record Profile (n : Nat) : Set where
  constructor profile
  field
    angle : Affine n
    first second : Env n → Bool

spin : Rotation → Triple → Triple
spin zero t = t
spin one t = rotate t
spin two t = rotate (rotate t)

paint : Bool → Bool → Triple → Triple
paint p s (bits a b c) = bits (xor p a) (xor s b) (xor (xor p s) c)

apply : ∀ {n} → Profile n → Env n → Triple → Triple
apply (profile k p s) x t = paint (p x) (s x) (spin (phase k x) t)

-- Recognition. Read a program from left to right, accumulating the
-- angle and the first two signs. Q changes no coefficient. G increments
-- the constant, and a gate increments just the named coefficient.
private
  constant : ∀ n → Affine n
  constant nil = bias zero
  constant (suc n) = coeff zero (constant n)

  shift : ∀ {n} → Affine n → Affine n
  shift (bias r) = bias (inc r)
  shift (coeff r k) = coeff r (shift k)

  bump : ∀ {n} → Fin n → Affine n → Affine n
  bump fzero (coeff r k) = coeff (inc r) k
  bump (fsuc j) (coeff r k) = coeff r (bump j k)

  base : ∀ {n} (x : Env n) → phase (constant n) x ≡ zero
  base {nil} tt = refl
  base {suc n} (false , x) = base {n} x
  base {suc n} (true , x) = base {n} x

  commute : ∀ r b a → term r b (inc a) ≡ inc (term r b a)
  commute _ false _ = refl
  commute zero true _ = refl
  commute one true _ = refl
  commute two true _ = refl

  shifted : ∀ {n} (k : Affine n) x → phase (shift k) x ≡ inc (phase k x)
  shifted (bias r) tt = refl
  shifted (coeff r k) (b , x) rewrite shifted k x = commute r b (phase k x)

  raised : ∀ {n} (j : Fin n) k x →
           phase (bump j k) x ≡ term one (lookup j x) (phase k x)
  raised fzero (coeff r k) (false , x) = refl
  raised fzero (coeff zero k) (true , x) = refl
  raised fzero (coeff one k) (true , x) = refl
  raised fzero (coeff two k) (true , x) with phase k x
  ... | zero = refl
  ... | one = refl
  ... | two = refl
  raised (fsuc j) (coeff r k) (b , x) rewrite raised j k x with lookup j x
  ... | false = refl
  ... | true = commute r b (phase k x)

  choose : Bool → Bool → Bool → Bool
  choose false a _ = a
  choose true _ b = b

  advance : ∀ {n} → Program n → Profile n → Profile n
  advance idle f = f
  advance Q (profile k p s) = profile k p (λ x → flip (s x))
  advance G (profile k p s) = profile (shift k) s (λ x → xor (p x) (s x))
  advance (gate j) (profile k p s) = profile (bump j k)
    (λ x → choose (lookup j x) (p x) (s x))
    (λ x → choose (lookup j x) (s x) (xor (p x) (s x)))
  advance (u then v) f = advance v (advance u f)

  spun : ∀ r t → spin (inc r) t ≡ rotate (spin r t)
  spun zero t = refl
  spun one t = refl
  spun two t = refl

  moved : ∀ p s t → paint s (xor p s) (rotate t) ≡ rotate (paint p s t)
  moved false false t = refl
  moved false true t = refl
  moved true false t = refl
  moved true true t = refl

  flipped : ∀ p s t → paint p (flip s) t ≡ invert (paint p s t)
  flipped false false t = refl
  flipped false true (bits _ false false) = refl
  flipped false true (bits _ false true) = refl
  flipped false true (bits _ true false) = refl
  flipped false true (bits _ true true) = refl
  flipped true false (bits _ _ false) = refl
  flipped true false (bits _ _ true) = refl
  flipped true true (bits _ false _) = refl
  flipped true true (bits _ true _) = refl

  advances : ∀ {n} (u : Program n) f x t →
             apply (advance u f) x t ≡ act u x (apply f x t)
  advances idle f x t = refl
  advances Q (profile k p s) x t = flipped (p x) (s x) _
  advances G (profile k p s) x t rewrite shifted k x | spun (phase k x) t =
    moved (p x) (s x) _
  advances (gate j) (profile k p s) x t rewrite raised j k x with lookup j x
  ... | false = refl
  ... | true rewrite spun (phase k x) t = moved (p x) (s x) _
  advances (u then v) f x t =
    trans (advances v (advance u f) x t) (cong (act v x) (advances u f x t))

  start : ∀ n → Profile n
  start n = profile (constant n) (λ _ → false) (λ _ → false)

recognize : ∀ {n} → Program n → Profile n
recognize {n} u = advance u (start n)

recognizes : ∀ {n} (u : Program n) x t → apply (recognize u) x t ≡ act u x t
recognizes {n} u x t = trans (advances u (start n) x t)
  (cong (λ a → act u x (spin a t)) (base {n} x))

-- Realization. Spell each coefficient by zero, one or two copies of
-- its gate. Realize arbitrary functions independently as flips of 101
-- (conjugated Q) and 011 (Q), after that rotation.
private
  copies : ∀ {n} → Rotation → Program n → Program n
  copies zero u = idle
  copies one u = u
  copies two u = u then u

  repeats : ∀ {n} r (u : Program n) x b → (∀ t → act u x t ≡ turn b t) →
            ∀ a t → act (copies r u) x (spin a t) ≡ spin (term r b a) t
  repeats zero u x false h a t = refl
  repeats zero u x true h a t = refl
  repeats one u x false h a t = h _
  repeats one u x true h a t = trans (h _) (sym (spun a t))
  repeats two u x false h a t = trans (h _) (h _)
  repeats two u x true h a t = trans (h _)
    (trans (cong rotate (repeats one u x true h a t)) (sym (spun (inc a) t)))

  sweep : ∀ {n m} → Affine n → (Fin n → Fin m) → Program m
  sweep (bias r) ρ = copies r G
  sweep (coeff r k) ρ = sweep k (λ j → ρ (fsuc j)) then copies r (gate (ρ fzero))

  sweeps : ∀ {n m} (k : Affine n) (ρ : Fin n → Fin m) x y →
           (∀ j → lookup (ρ j) y ≡ lookup j x) →
           ∀ t → act (sweep k ρ) y t ≡ spin (phase k x) t
  sweeps (bias zero) ρ tt y h t = refl
  sweeps (bias one) ρ tt y h t = refl
  sweeps (bias two) ρ tt y h t = refl
  sweeps (coeff r k) ρ (b , x) y h t
    rewrite sweeps k (λ j → ρ (fsuc j)) x y (λ j → h (fsuc j)) t =
      repeats r (gate (ρ fzero)) y b (λ z → cong (λ a → turn a z) (h fzero)) (phase k x) t

  combine : ∀ p s t → toggle s (rotate (rotate (toggle p (rotate t)))) ≡ paint p s t
  combine false false t = refl
  combine false true t = refl
  combine true false t = refl
  combine true true (bits _ _ false) = refl
  combine true true (bits _ _ true) = refl

synthesize : ∀ {n} → Profile n → Program n
synthesize (profile k p s) = sweep k (λ j → j) then
  G then realize (tabulate p) then G then G then realize (tabulate s)

synthesizes : ∀ {n} (f : Profile n) x t → act (synthesize f) x t ≡ apply f x t
synthesizes (profile k p s) x t =
  trans (universal s x _)
    (trans (cong (λ z → toggle (s x) (rotate (rotate z))) (universal p x _))
      (trans (combine (p x) (s x) _)
             (cong (paint (p x) (s x)) (sweeps k (λ j → j) x x (λ _ → refl) t))))

-- Uniqueness of the coefficients. Restrict to a zero first input, then
-- recover the missing coefficient by setting just that input to one.
private
  zeros : ∀ n → Env n
  zeros nil = tt
  zeros (suc n) = false , zeros n

  minus : Rotation → Rotation → Rotation
  minus zero a = a
  minus one a = inc (inc a)
  minus two a = inc a

  remove : ∀ a b → minus b (plus a b) ≡ a
  remove zero zero = refl
  remove zero one = refl
  remove zero two = refl
  remove one zero = refl
  remove one one = refl
  remove one two = refl
  remove two zero = refl
  remove two one = refl
  remove two two = refl

coefficients : ∀ {n} (k l : Affine n) → (∀ x → phase k x ≡ phase l x) → k ≡ l
coefficients (bias r) (bias s) h = cong bias (h tt)
coefficients {suc n} (coeff r k) (coeff s l) h
  with coefficients k l (λ x → h (false , x))
... | refl = cong (λ a → coeff a k)
  (trans (sym (remove r c)) (trans (cong (minus c) (h (true , zeros n))) (remove s c)))
  where c = phase k (zeros n)

-- One orbit suffices. The three packets with initial pairs 00, 10, 01
-- are available for either fixed parity e by OrbitHistory. Compare the
-- second output bit at each pair with its value at 00. It changes on
-- 01 only for the b coordinate, on both for c, on 10 only for a.
packet : Bool → Bool → Bool → Triple
packet e a b = bits a b (xor a (xor b e))

module Fixed (g : Command) (ok : Rule.Eligible g) where
  input : Bool → Bool → Input
  input a b = at g ok (History.bits g (a , b))

  available : ∀ a b → save (input a b) ≡ packet (History.code g) a b
  available a b = trans (cong (bits a _) (History.recurrence g ok (History.bits g (a , b))))
    (cong (λ z → packet (History.code g) (_×_.proj₁ z) (_×_.proj₂ z))
          (History.prefix g ok (a , b)))

  query : ∀ {n} (u : Program n) x a b → request u (x , input a b) ≡
          Triple.b (apply (recognize u) x (packet (History.code g) a b))
  query u x a b = trans (sound u x (input a b) (add stop))
    (cong Triple.b (trans (cong (act u x) (available a b))
                         (sym (recognizes u x (packet (History.code g) a b)))))

private
  detect : Bool → Bool → Bool → Rotation
  detect u v w with xor u v | xor u w
  ... | false | _ = zero
  ... | true | true = one
  ... | true | false = two

  identifies : ∀ e r s → let read = λ a b → xor s (Triple.b (spin r (packet e a b)))
                         in detect (read false false) (read true false) (read false true) ≡ r
  identifies _ zero false = refl
  identifies _ zero true = refl
  identifies false one false = refl
  identifies false one true = refl
  identifies true one false = refl
  identifies true one true = refl
  identifies _ two false = refl
  identifies _ two true = refl

  congruent : ∀ {a b c u v w} → a ≡ u → b ≡ v → c ≡ w → detect a b c ≡ detect u v w
  congruent refl refl refl = refl

  sign : ∀ (read : Rotation → Bool) {r s p q} →
         r ≡ s → xor p (read r) ≡ xor q (read s) → p ≡ q
  sign f {r} {p = p} {q} refl h = cancel p q (f r) h
    where
    cancel : ∀ b c d → xor b d ≡ xor c d → b ≡ c
    cancel false false _ _ = refl
    cancel true true _ _ = refl
    cancel false true false ()
    cancel false true true ()
    cancel true false false ()
    cancel true false true ()

open Profile

Same : ∀ {n} → (Triple → Bool) → Bool → Profile n → Profile n → Set
Same read e f h = ∀ x a b →
  read (apply f x (packet e a b)) ≡ read (apply h x (packet e a b))

-- Suffix G sees exactly the angle and the second sign. The empty
-- suffix additionally recovers the first sign. Sign uniqueness is
-- pointwise and does not require function extensionality.
second-unique : ∀ {n} e (f h : Profile n) → Same Triple.b e f h →
                (angle f ≡ angle h) × (∀ x → second f x ≡ second h x)
second-unique e (profile k p s) (profile l q v) eq = coefficients k l same ,
  λ x → sign (λ r → Triple.b (spin r (packet e false false)))
    {p = s x} {v x} (same x) (eq x false false)
  where
  same : ∀ x → phase k x ≡ phase l x
  same x = trans (sym (identifies e (phase k x) (s x)))
    (trans (congruent (eq x false false) (eq x true false) (eq x false true))
           (identifies e (phase l x) (v x)))

unique : ∀ {n} e (f h : Profile n) → Same Triple.a e f h → Same Triple.b e f h →
         (angle f ≡ angle h) × ((∀ x → first f x ≡ first h x) × (∀ x → second f x ≡ second h x))
unique e f h now next with second-unique e f h next
... | same , signs = same ,
  ((λ x → sign (λ r → Triple.a (spin r (packet e false false)))
    {p = first f x} {first h x} (cong (λ k → phase k x) same) (now x false false)) , signs)
