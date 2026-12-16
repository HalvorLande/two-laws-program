{-# OPTIONS --safe --without-K #-}

module Wall1.OrbitVariables where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (zero; suc)
open import Agda.Builtin.Sigma using (_,_; fst; snd)
open import LawV2.SelfContainmentGenerativity
  using (¬_; _×_; _,_; Fin; fzero; fsuc; Iso; iso-to-inj; cong; trans; sym)
open Iso using (to)
open _×_ using (proj₁; proj₂)
open import Wall1.TwoPins using (flip)
open import Wall1.CovariantFour using (module Action)
open import Wall1.Reconciliation using (identity; _then_)
open import Wall1.RetainSeal using (module Archived)
open Archived using (State; old; q; forward)
open import Wall1.RetainFour using
  (Command; Word; stop; prior; add; run; module Rule; hidden; after; maximal; immediate)
open Rule using (Eligible)
open import Wall1.CovariantAudit using (module Check)
open import Wall1.OrbitHistory using (chart; parity; predict; SameOrbit; code→orbit)
open import Wall1.OrbitDebt using (at; Triple; three; rotate; module Dynamics; eval; compile; correct)
open import Wall1.OrbitControl using
  (Env; lookup; Program; idle; G; Q; gate; turn; act; specialize; sound)
  renaming (_then_ to _▷_)

square : Command → Command
square g = g then g

-- A winning g rotates its triple. The first two entries are already
-- an injective chart for fixed g, so three steps restore the state.
cube : ∀ g → Eligible g → ∀ z → to g (to g (to g z)) ≡ z
cube g ok z = iso-to-inj (chart g ok) (cong pair cycle)
  where
  open Dynamics g ok
  pair : Triple → State
  pair t = Triple.a t , Triple.b t
  cycle : three g (to g (to g (to g z))) ≡ three g z
  cycle = trans (next (to g (to g z)))
    (cong rotate (trans (next (to g z)) (cong rotate (next z))))

-- Each call of g can be spelled by two calls of its square.
double : Word → Word
double stop = stop
double (prior w) = prior (double w)
double (add w) = add (add (double w))

respell : ∀ g → Eligible g → ∀ w z → run (square g) (double w) z ≡ run g w z
respell g ok stop z = refl
respell g ok (prior w) z = respell g ok w (forward q z)
respell g ok (add w) z = trans
  (cong (run (square g) (double w)) (cube g ok (to g z))) (respell g ok w (to g z))

square-wins : ∀ g → Eligible g → Eligible (square g)
square-wins g ok = maximal (square g) full
  where
  full : ∀ t → after (square g) t
  full t with Check.full g ok t
  ... | w , works = double w , λ z → trans (respell g ok w z) (works z)

-- The two commands are distinct on the common carrier, yet belong
-- to the same orbit. A variable ranges over representatives, not bits
-- of the orbit quotient.
distinct : ∀ g → Eligible g → ¬ (∀ z → to g z ≡ to (square g) z)
distinct g ok same = immediate g ok false
  (trans (sym (cong old (iso-to-inj g (same (false , false)))))
               (cong old (iso-to-inj g (same (false , true)))))

same-orbit : ∀ g → Eligible g → SameOrbit g (square g)
same-orbit g ok = code→orbit g (square g) ok (square-wins g ok)
  (trans (sym (predict g ok z))
    (trans (swap (old z) (old (to g z)) (old (to (square g) z)))
           (trans (cong (λ b → parity (old z , old (to (square g) z) , b))
                        (sym (cong old (cube g ok (to g z)))))
                  (predict (square g) (square-wins g ok) z))))
  where
  z : State
  z = false , false
  swap : ∀ a b c → parity (a , b , c) ≡ parity (a , c , b)
  swap false false false = refl
  swap false false true = refl
  swap false true false = refl
  swap false true true = refl
  swap true false false = refl
  swap true false true = refl
  swap true true false = refl
  swap true true true = refl

choice : Command → Bool → Command
choice g false = g
choice g true = square g

eligible-choice : ∀ g → Eligible g → ∀ b → Eligible (choice g b)
eligible-choice g ok false = ok
eligible-choice g ok true = square-wins g ok

-- The word g g X contains no test. Under the two substitutions it
-- acts as identity and g respectively.
step : Command → Bool → State → State
step g false z = z
step g true z = to g z

controlled : ∀ g → Eligible g → ∀ b z →
             to (square g then choice g b) z ≡ step g b z
controlled g ok false z = cube g ok z
controlled g ok true z = cube g ok (to g z)

-- One fixed reference g and n independently substitutable command
-- names are required. Repeated occurrences share the same binding.
-- Eligibility alone provides no right to request those substitutions.
bind : ∀ {n} → Command → Env n → Fin n → Command
bind g x i = choice g (lookup i x)

bindings-win : ∀ {n} g → Eligible g → ∀ (x : Env n) i → Eligible (bind g x i)
bindings-win g ok x i = eligible-choice g ok (lookup i x)

-- The translation uses composition and the supplied commands only.
-- In particular the execution of a gate never inspects its binding.
interpret : ∀ {n} → Program n → Command → (Fin n → Command) → Command
interpret idle g X = identity
interpret Q g X = hidden
interpret G g X = g
interpret (gate i) g X = square g then X i
interpret (p ▷ r) g X = interpret p g X then interpret r g X

module Simulation (g : Command) (ok : Eligible g) where
  open Dynamics g ok

  private
    turns : ∀ b z → three g (step g b z) ≡ turn b (three g z)
    turns false z = refl
    turns true z = next z

  simulate : ∀ {n} (p : Program n) x z →
    three g (to (interpret p g (bind g x)) z) ≡ act p x (three g z)
  simulate idle x z = refl
  simulate Q x z = prior-step z
  simulate G x z = next z
  simulate (gate i) x z =
    trans (cong (three g) (controlled g ok (lookup i x) z)) (turns (lookup i x) z)
  simulate (p ▷ r) x z = trans (simulate r x (to (interpret p g (bind g x)) z))
                               (cong (act r x) (simulate p x z))

  -- Agreement persists through any further ordinary word.
  agrees : ∀ {n} (p : Program n) x z w →
    run g w (to (interpret p g (bind g x)) z) ≡ run g (specialize p x w) z
  agrees p x z w = trans (sym (correct (at g ok (to (interpret p g (bind g x)) z)) w))
    (trans (cong (eval (compile w)) (simulate p x z)) (sym (sound p x (at g ok z) w)))

-- The reference can itself be a late port. All n + 1 ports range
-- independently over the SAME pair on the SAME carrier. Only the
-- reference port is distinguished by the syntax, neither of its values
-- is fixed. A single change of coordinates complements every port.
complement : ∀ {n} → Env n → Env n
complement {zero} x = x
complement {suc n} (b , x) = flip b , complement x

private
  flipped : ∀ {n} (i : Fin n) x → lookup i (complement x) ≡ flip (lookup i x)
  flipped fzero (b , x) = refl
  flipped (fsuc i) (b , x) = flipped i x

module Ports (g : Command) (ok : Eligible g) where
  h = fst (same-orbit g ok)

  private
    laws = snd (same-orbit g ok)
    module H = Action h (proj₁ laws) (proj₁ (proj₂ laws))

    exchange : ∀ b → H.Square (choice g b) (choice g (flip b))
    exchange false = proj₂ (proj₂ laws)
    exchange true z = trans (sym (cube g ok (to g (to h z))))
      (trans (cong (to (square g)) (exchange false z)) (exchange false (to g z)))

  execute : ∀ {n} → Program n → Bool → Env n → State → State
  execute p b x = to (interpret p (choice g b) (bind g x))

  conjugate : ∀ {n} (p : Program n) b x z →
    execute p (flip b) (complement x) (to h z) ≡ to h (execute p b x z)
  conjugate idle b x z = refl
  conjugate Q b x z = sym (proj₁ (proj₂ laws) z)
  conjugate G b x z = exchange b z
  conjugate (gate i) b x z rewrite flipped i x =
    trans (cong (to (choice g (flip (lookup i x))))
      (trans (cong (to (choice g (flip b))) (exchange b z)) (exchange b (execute G b x z))))
      (exchange (lookup i x) (to (square (choice g b)) z))
  conjugate (p ▷ r) b x z =
    trans (cong (execute r (flip b) (complement x)) (conjugate p b x z))
          (conjugate r b x (execute p b x z))

  -- A suffix also uses the supplied reference. The empty suffix gives
  -- a present reading. This is covariance, not invariance at fixed z.
  reply : ∀ {n} → Program n → Bool → Env n → State → Word → Bool
  reply p b x z w = run (choice g b) w (execute p b x z)

  visible : ∀ {n} (p : Program n) b x z w →
    reply p (flip b) (complement x) (to h z) w ≡ reply p b x z w
  visible p b x z w = trans (cong (run (choice g (flip b)) w) (conjugate p b x z))
    (H.word (choice g b) (choice g (flip b)) (exchange b) w (execute p b x z))

  -- To check an equality universally, it suffices to check the slice
  -- where the first port denotes g, with all other ports and starts free.
  actions : ∀ {n} (p r : Program n) →
    (∀ x z → execute p false x z ≡ execute r false x z) →
    ∀ b x z → execute p b x z ≡ execute r b x z
  actions p r eq false = eq
  actions p r eq true x z = iso-to-inj h (trans (sym (conjugate p true x z))
    (trans (eq (complement x) (to h z)) (conjugate r true x z)))

  replies : ∀ {n} (p r : Program n) w →
    (∀ x z → reply p false x z w ≡ reply r false x z w) →
    ∀ b x z → reply p b x z w ≡ reply r b x z w
  replies p r w eq false = eq
  replies p r w eq true x z = trans (sym (visible p true x z w))
    (trans (eq (complement x) (to h z)) (visible r true x z w))

-- Opposite order of delivery. Retain bindings first, then answer
-- programs. Even a single relative gate with NO further suffix forces
-- each binding to survive. No inverse-receipt operation is assumed.
module Alignment (g : Command) (ok : Eligible g) where
  open import LawV2.SelfContainmentGenerativity using (tt; Injective)
  import Wall1.OrbitHistory as History
  open Ports g ok using (reply)

  probe : State
  probe = History.bits g (false , true)

  private
    sees : ∀ b → old (step g b probe) ≡ b
    sees false = cong proj₁ (History.prefix g ok (false , true))
    sees true  = cong proj₂ (History.prefix g ok (false , true))

  read-port : ∀ {n} (x : Env n) i → reply (gate i) false x probe stop ≡ lookup i x
  read-port x i = trans (cong old (controlled g ok (lookup i x) probe)) (sees _)

  -- Each binding has the same individual orbit, independently of its
  -- relative value on the shared target.
  same : ∀ b → History.code (choice g b) ≡ History.code g
  same false = refl
  same true = sym (History.orbit→code g (square g) ok (square-wins g ok) (same-orbit g ok))

  private
    rebuild : ∀ n → (Fin n → Bool) → Env n
    rebuild zero f = tt
    rebuild (suc n) f = f fzero , rebuild n (λ j → f (fsuc j))

    rebuilds : ∀ n (x : Env n) f → (∀ i → f i ≡ lookup i x) → rebuild n f ≡ x
    rebuilds zero tt f h = refl
    rebuilds (suc n) (b , x) f h rewrite h fzero |
      rebuilds n x (λ j → f (fsuc j)) (λ j → h (fsuc j)) = refl

    constant : ∀ n → Bool → Env n
    constant zero _ = tt
    constant (suc n) b = b , constant n b

  module Lower {n C} (store : Env n → C) (ask : C → Program n → Bool)
               (exact : ∀ x p → ask (store x) p ≡ reply p false x probe stop) where
    unpack : C → Env n
    unpack c = rebuild n (λ i → ask c (gate i))

    recover : ∀ x → unpack (store x) ≡ x
    recover x = rebuilds n x _ (λ i → trans (exact x (gate i)) (read-port x i))

    injective : Injective store
    injective {x} {y} e = trans (sym (recover x)) (trans (cong unpack e) (recover y))

    -- Any implementation blind to changing representatives one port
    -- at a time is blind to every assignment in this two-choice domain.
    IndividualOnly : Set
    IndividualOnly = ∀ x y →
      (∀ i → History.code (bind g x i) ≡ History.code (bind g y i)) → store x ≡ store y

    lost : Fin n → ¬ IndividualOnly
    lost j forget = different j (injective (forget (constant n false) (constant n true)
      (λ i → trans (same (lookup i (constant n false))) (sym (same (lookup i (constant n true)))))))
      where
      different : ∀ {m} → Fin m → ¬ (constant m false ≡ constant m true)
      different fzero ()
      different (fsuc _) ()
