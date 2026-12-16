{-# OPTIONS --safe --without-K #-}

module Wall1.OrbitHistory where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import LawV2.SelfContainmentGenerativity
  using (⊥; ⊥-elim; ¬_; _×_; _,_; _⊎_; inl; inr; cong; trans; sym; Iso; iso; iso-to-inj)
open import Wall1.TwoPins using (flip; moved)
open import Wall1.OriginHandoff using (module Controls)
open import Wall1.RetainSeal using (module Archived)
open Archived using (State; forward; q; old)
open import Wall1.Reconciliation using (identity; _then_)
open import Wall1.RetainFour using
  (Command; module Rule; Word; stop; prior; add; run; t1001; after; cannot-miss
  ; immediate; view; best; tied; witness; rival; hidden; module Single)
open import Wall1.CovariantFour using (Visible; Commutes; module Action)
open Rule using (Eligible)
open Iso
open _×_ using (proj₂)

-- The observations are consecutive reads with no reset, and a read
-- leaves the state alone. The initial state is not disclosed.
xor : Bool → Bool → Bool
xor false b = b
xor true  b = flip b

bits : Command → State → State
bits g z = old z , old (to g z)

-- Use (r z, r g z) as coordinates. A winning command separates the
-- two states of each visible fiber by RetainFour.immediate. Every
-- bijection on a pair is its own inverse and respects the hidden flip.
private
  double : ∀ (f : Bool → Bool) → ¬ (f false ≡ f true) → ∀ b → f (f b) ≡ b
  double f ne false with f false in l | f true in r
  ... | false | _ = l
  ... | true | false = r
  ... | true | true = ⊥-elim (ne refl)
  double f ne true with f false in l | f true in r
  ... | _ | true = r
  ... | true | false = l
  ... | false | false = ⊥-elim (ne refl)

  other : ∀ {a b} → ¬ (a ≡ b) → b ≡ flip a
  other {true} {false} ne = refl
  other {false} {true} ne = refl
  other {true} {true} ne = ⊥-elim (ne refl)
  other {false} {false} ne = ⊥-elim (ne refl)

  toggled : ∀ (f : Bool → Bool) → ¬ (f false ≡ f true) →
            ∀ b → f (Controls.flip b) ≡ Controls.flip (f b)
  toggled f ne false with f false in l | f true in r
  ... | false | true = refl
  ... | true | false = refl
  ... | false | false = ⊥-elim (ne refl)
  ... | true | true = ⊥-elim (ne refl)
  toggled f ne true with f false in l | f true in r
  ... | false | true = refl
  ... | true | false = refl
  ... | false | false = ⊥-elim (ne refl)
  ... | true | true = ⊥-elim (ne refl)

  pair : ∀ {a b c d : Bool} → a ≡ c → b ≡ d → _≡_ {A = State} (a , b) (c , d)
  pair refl refl = refl

prefix : ∀ g → Eligible g → ∀ u → bits g (bits g u) ≡ u
prefix g w (i , j) = pair refl (double (view g i) (immediate g w i) j)

hidden-step : ∀ g → Eligible g → ∀ z → bits g (forward q z) ≡ forward q (bits g z)
hidden-step g w (i , j) = pair refl (toggled (view g i) (immediate g w i) j)

chart : ∀ g → Eligible g → Command
chart g w = iso (bits g) (bits g) (prefix g w) (prefix g w)

-- Define the orbit bit from a fixed prefix in these coordinates.
-- The recurrence below shows how to recover it from ANY initial state.
code : Command → Bool
code g = old (to g (to g (bits g (false , false))))

private
  negate : State → State
  negate (a , b) = flip a , flip b

  commute : ∀ z → forward q (negate z) ≡ negate (forward q z)
  commute (i , false) = refl
  commute (i , true) = refl

  -- Commutation with simultaneous negation would make every word
  -- anticorrelated on opposite states. Equality (1001) would be lost.
  excluded : ∀ k → Eligible k → (∀ z → to k (negate z) ≡ negate (to k z)) → ⊥
  excluded k w eq = cannot-miss k w t1001 (λ ()) lost
    where
    anti : ∀ t z → run k t (negate z) ≡ flip (run k t z)
    anti stop z = refl
    anti (prior t) z = trans (cong (run k t) (commute z)) (anti t (forward q z))
    anti (add t) z = trans (cong (run k t) (eq z)) (anti t (to k z))

    lost : ¬ after k t1001
    lost (t , law) = moved true
      (trans (sym (cong flip (law (false , false))))
        (trans (sym (anti t (false , false))) (law (true , true))))

  module Normal (g : Command) (w : Eligible g) where
    module A = Action (chart g w) (λ _ → refl) (hidden-step g w)
    k = A.conjugate g

    -- In the new coordinates k(i,j) = (j, F(i,j)).
    first : ∀ i j → old (to k (i , j)) ≡ j
    first i j = cong proj₂ (prefix g w (i , j))

    F : Bool → Bool → Bool
    F i j = proj₂ (to k (i , j))

    -- Invertibility forces dependence on i.
    vertical : ∀ j → F true j ≡ flip (F false j)
    vertical j = other λ eq → impossible (cong old (iso-to-inj k
      (pair (trans (first false j) (sym (first true j))) eq)))
      where
      impossible : ¬ (false ≡ true)
      impossible ()

    -- If the second bit were ignored, simultaneous negation would
    -- commute with k as well as the old q.
    depends : ¬ (F false false ≡ F false true)
    depends same = excluded k (A.again g w) square
      where
      change : ∀ j → F false (flip j) ≡ F false j
      change false = sym same
      change true = same

      twice : ∀ b → flip (flip b) ≡ b
      twice false = refl
      twice true = refl

      second : ∀ i j → F (flip i) (flip j) ≡ flip (F i j)
      second false j = trans (vertical (flip j)) (cong flip (change j))
      second true j = trans (change j)
        (sym (trans (cong flip (vertical j)) (twice (F false j))))

      square : ∀ z → to k (negate z) ≡ negate (to k z)
      square (i , j) = pair
        (trans (first (flip i) (flip j)) (sym (cong flip (first i j))))
        (second i j)

    first-row : ∀ j → F false j ≡ xor j (code g)
    first-row false = refl
    first-row true = other depends

    form : ∀ i j → F i j ≡ xor i (xor j (code g))
    form false j = first-row j
    form true j = trans (vertical j) (cong flip (first-row j))

recurrence : ∀ g → Eligible g → ∀ z →
  old (to g (to g z)) ≡ xor (old z) (xor (old (to g z)) (code g))
recurrence g w z =
  trans (sym (cong (λ u → old (to g (to g u))) (prefix g w z)))
    (Normal.form g w (old z) (old (to g z)))

-- A single run of length three gives the orbit bit.
Triple = Bool × Bool × Bool

recording : Command → State → Triple
recording g z = old z , old (to g z) , old (to g (to g z))

parity : Triple → Bool
parity (u , v , w) = xor v (xor u w)

private
  cancel : ∀ u v → xor u (xor u v) ≡ v
  cancel false v = refl
  cancel true false = refl
  cancel true true = refl

predict : ∀ g → Eligible g → ∀ z → parity (recording g z) ≡ code g
predict g w z =
  let u = old z ; v = old (to g z)
  in trans (cong (λ t → xor v (xor u t)) (recurrence g w z))
     (trans (cong (xor v) (cancel u (xor v (code g)))) (cancel v (code g)))

-- Exact support of the three-read experiment. Every input pair is
-- realizable, and its third read is fixed by the recurrence.
Realizes : Command → Triple → Set
Realizes g t = Σ State (λ z → recording g z ≡ t)

sound : ∀ g → Eligible g → ∀ t → Realizes g t → parity t ≡ code g
sound g w .(recording g z) (z , refl) = predict g w z

complete : ∀ g → Eligible g → ∀ t → parity t ≡ code g → Realizes g t
complete g w (u , v , t) eq = z , trans
  (cong (λ k → old z , old (to g z) , k) (recurrence g w z))
  (trans (cong extend (prefix g w (u , v))) (cong (λ k → u , v , k) last))
  where
  z = bits g (u , v)
  extend : State → Triple
  extend (i , j) = i , j , xor i (xor j (code g))
  last : xor u (xor v (code g)) ≡ t
  last = trans (cong (λ e → xor u (xor v e)) (sym eq))
           (trans (cong (xor u) (cancel v (xor u t))) (cancel u t))

-- The equivalence is for the old interface (r, q) with fixed Bool
-- labels. h must preserve both r and q and intertwine the commands.
SameOrbit : Command → Command → Set
SameOrbit g k = Σ Command (λ h → Visible h × Commutes h ×
                                      (∀ z → to k (to h z) ≡ to h (to g z)))

orbit→code : ∀ g k → Eligible g → Eligible k → SameOrbit g k → code g ≡ code k
orbit→code g k w v (h , vis , comm , square) =
  trans (sym (predict g w z))
    (trans (sym (cong parity readings)) (predict k v (to h z)))
  where
  z : State
  z = false , false
  module H = Action h vis comm
  lift : ∀ {i j u a b c : Bool} → i ≡ a → j ≡ b → u ≡ c →
         _≡_ {A = Triple} (i , j , u) (a , b , c)
  lift refl refl refl = refl
  readings : recording k (to h z) ≡ recording g z
  readings = lift (vis z) (H.word g k square (add stop) z)
                           (H.word g k square (add (add stop)) z)

code→orbit : ∀ g k → Eligible g → Eligible k → code g ≡ code k → SameOrbit g k
code→orbit g k w v eq = h , (λ _ → refl) , comm , square
  where
  h = chart g w then chart k v

  comm : Commutes h
  comm z = trans (cong (bits k) (hidden-step g w z)) (hidden-step k v (bits g z))

  advance : Bool → State → State
  advance e (i , j) = j , xor i (xor j e)

  step : ∀ c → Eligible c → ∀ z → bits c (to c z) ≡ advance (code c) (bits c z)
  step c u z = pair refl (recurrence c u z)

  align : ∀ z → bits k (to h z) ≡ bits g z
  align z = prefix k v (bits g z)

  square : ∀ z → to k (to h z) ≡ to h (to g z)
  square z = iso-to-inj (chart k v)
    (trans (step k v (to h z))
    (trans (cong (advance (code k)) (align z))
    (trans (cong (λ e → advance e (bits g z)) (sym eq))
    (trans (sym (step g w z)) (sym (align (to g z)))))))

-- These witnesses already win under the original selector.
both-classes : ∀ b → Σ Command (λ g → Eligible g × (code g ≡ b))
both-classes false = rival , tied , refl
both-classes true  = witness , best , refl

-- Every pair of reads is possible under both winners. No decision
-- function of the pair, even a nonlinear one, can recover the orbit.
short : (decode : State → Bool) →
        (∀ g → Eligible g → ∀ z → decode (bits g z) ≡ code g) → ⊥
short decode correct = impossible (trans (sym (at rival tied)) (at witness best))
  where
  u : State
  u = false , false
  at : ∀ g → Eligible g → decode u ≡ code g
  at g w = trans (sym (cong decode (prefix g w u))) (correct g w (bits g u))
  impossible : ¬ (false ≡ true)
  impossible ()

-- A stronger lower bound. The first reading may follow any fixed
-- word. The second may follow any further word chosen from the first
-- reading. No reset, extra input, or observation of the state is used.
private
  execute : Command → Word → Command
  execute g stop = identity
  execute g (prior t) = hidden then execute g t
  execute g (add t) = g then execute g t

  exec-read : ∀ g t z → old (to (execute g t) z) ≡ run g t z
  exec-read g stop z = refl
  exec-read g (prior t) z = exec-read g t (forward q z)
  exec-read g (add t) z = exec-read g t (to g z)

  -- There is a state with first reading 1 whose second reading under
  -- f differs from that of 00. Three points cannot map into one fiber.
  opposite : ∀ f → Σ Bool (λ b → ¬ (view f true b ≡ view f false false))
  opposite f with decide (view f true false) (view f false false)
    where
    decide : ∀ a b → (a ≡ b) ⊎ ¬ (a ≡ b)
    decide false false = inl refl
    decide true true = inl refl
    decide false true = inr (λ ())
    decide true false = inr (λ ())
  ... | inr ne = false , ne
  ... | inl eq = true , λ bad →
    Single.outside f true (trans eq (sym bad)) false false (λ ()) eq

  -- This map is NOT an old symmetry: it reverses the visible bit.
  -- It intertwines witness with rival and commutes with q.
  turn : State → State
  turn (i , j) = flip i , j

  cross : ∀ z → to rival (turn z) ≡ turn (to witness z)
  cross (false , false) = refl
  cross (false , true) = refl
  cross (true , false) = refl
  cross (true , true) = refl

  reverse-read : ∀ t z → run rival t (turn z) ≡ flip (run witness t z)
  reverse-read stop z = refl
  reverse-read (prior t) z = reverse-read t (forward q z)
  reverse-read (add t) z = trans (cong (run rival t) (cross z))
    (reverse-read t (to witness z))

  collision : ∀ t → Σ Bool (λ b → run rival t (false , b) ≡ run witness t (false , false))
  collision t with opposite (execute witness t)
  ... | b , ne = b , trans (reverse-read t (true , b)) (sym (other unequal))
    where
    unequal : ¬ (run witness t (true , b) ≡ run witness t (false , false))
    unequal e = ne (trans (exec-read witness t (true , b))
                    (trans e (sym (exec-read witness t (false , false)))))

observe : Word → (Bool → Word) → Command → State → State
observe pre next g u = old z , run g (next (old z)) z
  where
  z = to (execute g pre) u

adaptive-short : (pre : Word) (next : Bool → Word) (decode : State → Bool) →
                 (∀ g → Eligible g → ∀ u → decode (observe pre next g u) ≡ code g) → ⊥
adaptive-short pre next decode correct with collision (next false)
... | b , same = impossible
    (trans (sym (at rival tied (false , b)))
      (trans (cong decode (pair refl same)) (at witness best (false , false))))
  where
  at : ∀ g → Eligible g → ∀ z → decode (old z , run g (next (old z)) z) ≡ code g
  at g w z = trans (sym (cong (λ x → decode (old x , run g (next (old x)) x))
                    (to-from (execute g pre) z)))
               (correct g w (from (execute g pre) z))
  impossible : ¬ (false ≡ true)
  impossible ()
