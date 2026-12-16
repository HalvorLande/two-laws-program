{-# OPTIONS --safe --without-K #-}

module Wall1.IndependentSlots where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import LawV2.SelfContainmentGenerativity
  using (¬_; tt; _×_; _,_; cong; trans; sym; Fin; fzero; fsuc; Iso)
open Iso using (to)
open _×_ using (proj₁; proj₂)
open import Wall1.RetainSeal using (module Archived)
open Archived using (State; old; q; forward)
open import Wall1.RetainFour using (Command; Word; stop; run; module Rule)
open import Wall1.TwoPins using (flip)
import Wall1.OrbitHistory as History
open import Wall1.OrbitDebt using (Triple; three; save)
open import Wall1.OrbitControl using
  (Env; lookup; Program; idle; Q; G; gate; _then_; Table; value; tabulate; computes; realize; realizes;
   toggle; Service; reading)
open import Wall1.OrbitVariables using
  (choice; eligible-choice; cube; distinct; module Ports; module Simulation; module Alignment)
open import Wall1.OriginCallback using (Delayed)

-- A comparison client below only receives synchronized fillings.
diagonal : ∀ n → Bool → Env n
diagonal zero _ = tt
diagonal (suc n) b = b , diagonal n b

-- T n consists of admitted expressions on one common target. Only T 0
-- is executable. The two substitutions name actual closed fillers g,g².
-- Each fills just the first place and leaves the rest as a term.
-- Nothing here asserts that all Program terms are admitted, or that
-- a term (open or closed) can survive erasure as a public record.
record Signature : Set₁ where
  field
    T : Nat → Set
    execute₀ : T zero → State → State
    hidden : T zero
    slot : T 1
    seq : ∀ {n} → T n → T n → T n
    left right : ∀ {n} → T n → T (suc n)
    plug : ∀ {n} → Bool → T (suc n) → T n

  -- Derived simultaneous assignment, by iteration of one-place filling.
  close : ∀ {n} → T n → Env n → T zero
  close {zero} u tt = u
  close {suc n} u (b , x) = close (plug b u) x

  perform : ∀ {n} → T n → Env n → State → State
  perform u x = execute₀ (close u x)

  -- Structural equations need only hold as observations after filling
  -- the remaining places. They do not identify expressions or proofs.
  _≈_ : ∀ {n} → T n → T n → Set
  p ≈ r = ∀ x z → perform p x z ≡ perform r x z

record Stage (g : Command) : Set₁ where
  field operations : Signature
  open Signature operations public
  field
    flips : ∀ z → execute₀ hidden z ≡ forward q z
    beta : ∀ b z → execute₀ (plug b slot) z ≡ to (choice g b) z
    chain : ∀ p r z → execute₀ (seq p r) z ≡ execute₀ r (execute₀ p z)
    distribute : ∀ {n} b (p r : T (suc n)) →
                 plug b (seq p r) ≈ seq (plug b p) (plug b r)
    -- Adding an unused place on the left or right.
    discard : ∀ {n} b (p : T n) → plug b (left p) ≈ p
    vacant : ∀ b (p : T zero) → plug b (right p) ≈ p
    commute : ∀ {n} b (p : T (suc n)) → plug b (right p) ≈ right (plug b p)

module Generate (g : Command) (ok : Rule.Eligible g) (S : Stage g) where
  open Stage S
  open Ports g ok using (execute; reply)

  sequence : ∀ {n} (p r : T n) x z →
             perform (seq p r) x z ≡ perform r x (perform p x z)
  sequence {zero} p r tt z = chain p r z
  sequence {suc n} p r (b , x) z =
    trans (distribute b p r x z) (sequence (plug b p) (plug b r) x z)

  private
    drop-last : ∀ n → Env (suc n) → Env n
    drop-last zero _ = tt
    drop-last (suc n) (b , x) = b , drop-last n x

    unused : ∀ {n} (u : T n) x z →
             perform (right u) x z ≡ perform u (drop-last n x) z
    unused {zero} u (b , tt) z = vacant b u tt z
    unused {suc n} u (b , x) z =
      trans (commute b u x z) (unused (plug b u) x z)

    head : ∀ n → T (suc n)
    head zero = slot
    head (suc n) = right (head n)

    first : ∀ n b x z → perform (head n) (b , x) z ≡ to (choice g b) z
    first zero b tt z = beta b z
    first (suc n) b x z =
      trans (unused (head n) (b , x) z) (first n b (drop-last n x) z)

    fixed : ∀ n → T n
    fixed zero = hidden
    fixed (suc n) = left (fixed n)

    old-flip : ∀ n x z → perform (fixed n) x z ≡ forward q z
    old-flip zero tt z = flips z
    old-flip (suc n) (b , x) z =
      trans (discard b (fixed n) x z) (old-flip n x z)

  nonconstant : ¬ (∀ z → perform slot (false , tt) z ≡ perform slot (true , tt) z)
  nonconstant h = distinct g ok (λ z → trans (sym (beta false z)) (trans (h z) (beta true z)))

  -- One occurrence, moved by weakening, supplies any coordinate.
  port : ∀ {n} → Fin n → T n
  port {suc n} fzero = head n
  port (fsuc i) = left (port i)

  independent : ∀ {n} (i : Fin n) x z →
                perform (port i) x z ≡ to (choice g (lookup i x)) z
  independent {suc n} fzero (b , x) z = first n b x z
  independent (fsuc i) (b , x) z =
    trans (discard b (port i) x z) (independent i x z)

  -- The reference itself is a late port. A slot occurs several times
  -- with the same filling. The gate uses no inspection of that filling.
  build : ∀ {n} → Program n → T (suc n)
  build {n} idle = seq (head n) (seq (head n) (head n))
  build {n} Q = fixed (suc n)
  build {n} G = head n
  build {n} (gate i) = seq (head n) (seq (head n) (port (fsuc i)))
  build (p then r) = seq (build p) (build r)

  private
    pair : ∀ {n} (p r : T n) x (f h : State → State) →
           (∀ z → perform p x z ≡ f z) → (∀ z → perform r x z ≡ h z) →
           ∀ z → perform (seq p r) x z ≡ h (f z)
    pair p r x f h a b z = trans (sequence p r x z) (trans (b _) (cong h (a z)))

    twice : ∀ n (r : T (suc n)) b x (h : State → State) →
            (∀ z → perform r (b , x) z ≡ h z) →
            ∀ z → perform (seq (head n) (seq (head n) r)) (b , x) z ≡
                  h (to (choice g b) (to (choice g b) z))
    twice n r b x h a = pair (head n) (seq (head n) r) (b , x) (to (choice g b))
      (λ z → h (to (choice g b) z)) (first n b x)
      (pair (head n) r (b , x) (to (choice g b)) h (first n b x) a)

  builds : ∀ {n} (p : Program n) b x z → perform (build p) (b , x) z ≡ execute p b x z
  builds {n} idle b x z = trans (twice n (head n) b x (to (choice g b)) (first n b x) z)
    (cube (choice g b) (eligible-choice g ok b) z)
  builds {n} Q b x z = old-flip (suc n) (b , x) z
  builds {n} G b x z = first n b x z
  builds {n} (gate i) b x = twice n (port (fsuc i)) b x
    (to (choice g (lookup i x))) (independent (fsuc i) (b , x))
  builds (p then r) b x = pair (build p) (build r) (b , x)
    (execute p b x) (execute r b x) (builds p b x) (builds r b x)

  replies : ∀ {n} (p : Program n) b x z w →
            run (choice g b) w (perform (build p) (b , x) z) ≡ reply p b x z w
  replies p b x z w = cong (run (choice g b) w) (builds p b x z)

  -- G Q G G complements the first and third bits in the chart of the
  -- supplied reference. It complements the visible output of ANY term.
  private
    suffix : ∀ {n} → Program n
    suffix = G then Q then G then G

    changes : ∀ {n} b (x : Env n) z → old (perform (build suffix) (b , x) z) ≡ flip (old z)
    changes {n} b x z = trans (cong old (builds (suffix {n}) b x z))
      (cong Triple.a (Simulation.simulate (choice g b) (eligible-choice g ok b) (suffix {n}) x z))

  complement : ∀ {n} → T (suc n) → T (suc n)
  complement u = seq u (build suffix)

  complements : ∀ {n} (u : T (suc n)) b x z →
                old (perform (complement u) (b , x) z) ≡ flip (old (perform u (b , x) z))
  complements {n} u b x z = trans (cong old (sequence u (build suffix) (b , x) z))
    (changes {n} b x (perform u (b , x) z))

  -- A minimal delayed exercise. Fix the first slot to g, the starting
  -- chart pair to 00, and ask only for the final visible bit. The other
  -- slots are filled after any storage decision.
  start : State
  start = History.bits g (false , false)

  issue : ∀ {n} → T (suc n) → Env n → Bool
  issue u x = old (perform u (false , x) start)

  express : ∀ {n} → Table n → T (suc n)
  express t = build (realize t then G)

  expresses : ∀ {n} (t : Table n) x → issue (express t) x ≡ value t x
  expresses t x = trans (cong old (builds (realize t then G) false x start))
    (trans (cong Triple.a (Simulation.simulate g ok (realize t then G) x start))
      (trans (cong Triple.b (realizes t x (three g start))) (reveals (value t x))))
    where
    low : Triple.b (three g start) ≡ false
    low = cong proj₂ (History.prefix g ok (false , false))
    reveals : ∀ d → Triple.b (toggle d (three g start)) ≡ d
    reveals false = low
    reveals true = cong flip low

  -- Availability as an open expression is distinct from storing that
  -- expression across erasure. This additional premise alone introduces
  -- a persistent code. It suffices for the entire OrbitControl table
  -- service, with no assumptions about how a code is implemented.
  Archive : Nat → Set → Set
  Archive n C = Delayed (issue {n}) C

  transfer : ∀ {n C} → Archive n C → Service n C
  transfer d = record
    { send = λ t → send (express t)
    ; run = λ c → λ { (x , i) → Triple.b (toggle (ask c x) (save i)) }
    ; law = λ t → λ { (x , i) → trans
        (cong (λ b → Triple.b (toggle b (save i))) (trans (law (express t) x) (expresses t x)))
        (sym (reading t x i)) } }
    where open Delayed d renaming (run to ask)

  -- Restrict just the client's later inputs, leaving the term language
  -- unchanged. Two bits now suffice at every arity, and both are needed
  -- as soon as there is at least one variable after the reference.
  sync : ∀ {n} → T (suc n) → Bool → Bool
  sync {n} u b = issue u (diagonal n b)

  private
    select : Bool × Bool → Bool → Bool
    select (a , _) false = a
    select (_ , c) true = c

  two-bits : ∀ n → Delayed (sync {n}) (Bool × Bool)
  two-bits n = record
    { send = λ u → sync u false , sync u true
    ; run = select ; law = λ u → λ { false → refl ; true → refl } }

  module Sharp {n C} (d : Delayed (sync {suc n}) C) where
    open Delayed d renaming (run to ask)

    encode : Bool × Bool → C
    encode pair = send (express (tabulate (λ x → select pair (lookup fzero x))))

    decode : C → Bool × Bool
    decode c = ask c false , ask c true

    private
      exact : ∀ t b → ask (encode t) b ≡ select t b
      exact t b = trans (law (express (tabulate f)) b)
        (trans (expresses (tabulate f) x) (computes f x))
        where
        f = λ (y : Env (suc n)) → select t (lookup fzero y)
        x = diagonal (suc n) b

    retract : ∀ t → decode (encode t) ≡ t
    retract t rewrite exact t false | exact t true = refl

-- A separate model of reuse with renamings and a shared target.
-- A single external choice fills every auxiliary port. Both choices
-- remain available at each site and composition is unchanged. The
-- missing operation is filling one site while leaving others open.
module Synchronous (g : Command) (ok : Rule.Eligible g) where
  open Ports g ok using (execute; reply)
  open Alignment g ok using (probe; read-port)

  same : ∀ {n} (i : Fin n) b → lookup i (diagonal n b) ≡ b
  same fzero b = refl
  same (fsuc i) b = same i b

  rename : ∀ {n m} → (Fin n → Fin m) → Program n → Program m
  rename ρ idle = idle
  rename ρ Q = Q
  rename ρ G = G
  rename ρ (gate i) = gate (ρ i)
  rename ρ (u then v) = rename ρ u then rename ρ v

  stable : ∀ {n m} (ρ : Fin n → Fin m) (u : Program n) b z →
           execute (rename ρ u) false (diagonal m b) z ≡ execute u false (diagonal n b) z
  stable ρ idle b z = refl
  stable ρ Q b z = refl
  stable ρ G b z = refl
  stable ρ (gate i) b z rewrite same (ρ i) b | same i b = refl
  stable {n} ρ (u then v) b z = trans (stable ρ v b _)
    (cong (execute v false (diagonal n b)) (stable ρ u b z))

  test : Fin 2 → Env 2 → Bool
  test i x = reply (gate i) false x probe stop

  individual : ∀ i b → test i (diagonal 2 b) ≡ b
  individual i b = trans (read-port (diagonal 2 b) i) (same i b)

  -- Both names pass every individual test. They agree throughout the
  -- synchronized experiment and separate on the missing mixed input.
  mixed : ¬ (test fzero (false , (true , tt)) ≡ test (fsuc fzero) (false , (true , tt)))
  mixed eq = apart (trans (sym (read-port x fzero)) (trans eq (read-port x (fsuc fzero))))
    where
    x : Env 2
    x = false , (true , tt)
    apart : ¬ (false ≡ true)
    apart ()
