{-# OPTIONS --safe --without-K #-}

module Wall1.RetainFour where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst)
open import LawV2.SelfContainmentGenerativity
  using (⊥; ⊥-elim; ¬_; _⊎_; inl; inr; tt; _×_; _,_; cong; sym; trans; Iso; iso; iso-to-inj; ≤-refl)
open import Wall1.TwoRegimes using (Cone; module Select; module ReturnToOpen)
open import Wall1.TwoPins using (flip; moved; equal)
open import Wall1.RetainSeal using (module Archived)
open import Wall1.OriginSites using (module Residual)
open import Wall1.Reconciliation using (identity; _then_)
open ReturnToOpen.Next using (successor; paid-clear; successor-report; successor-complete)
open Archived using (State; forward; q; old; later; start; different)
open Iso
open _×_ using (proj₁; proj₂)

-- A new experiment on a clear ledger. Every reversible command at
-- unit burden is offered as an atom. All balanced binary readings
-- are scored alike. No preferred command, hidden bit or test bonus.
Command = Iso State State

data Test : Set where
  t0011 t1100 t0101 t1010 t1001 t0110 : Test

read : Test → State → Bool
read t0011 = old
read t1100 z = flip (old z)
read t0101 = later
read t1010 z = flip (later z)
read t1001 (a , b) = equal a b
read t0110 (a , b) = flip (equal a b)

-- Reachable test = issue any finite word and use the one old reader.
data Word : Set where
  stop : Word
  prior add : Word → Word

run : Command → Word → State → Bool
run g stop z = old z
run g (prior w) z = run g w (forward q z)
run g (add w) z = run g w (to g z)

after : Command → Test → Set
after g t = Σ Word (λ w → ∀ z → run g w z ≡ read t z)

c : Cone successor
c = record
  { X = Command ; offer = λ _ → ReturnToOpen.new-offer
  ; Part = λ _ _ → ⊥ ; Test = Test ; before = λ t → t ≡ t0011
  ; after = after ; weakening = λ { g .t0011 refl → stop , λ _ → refl }
  ; burden = λ _ → 1 ; Critical = λ _ n → LawV2.SelfContainmentGenerativity._≤_ n 1 }

module Rule = Select successor-report c
open Rule using (Eligible; admit; extend)

-- Existence of a command attaining every test is proved only after
-- defining the cone. This example cycles 00,01,10 and fixes 11.
rotate : State → State
rotate (u , v) = v , equal u v

cube : ∀ z → rotate (rotate (rotate z)) ≡ z
cube (false , false) = refl
cube (false , true) = refl
cube (true , false) = refl
cube (true , true) = refl

witness : Command
witness = iso rotate (λ z → rotate (rotate z)) cube cube

program : Test → Word
program t0011 = stop
program t0101 = add stop
program t1001 = add (add stop)
program t1010 = prior (add stop)
program t0110 = prior (add (add stop))
program t1100 = add (prior (add (add stop)))

works : ∀ t z → run witness (program t) z ≡ read t z
works t0011 z = refl
works t0101 (u , v) = refl
works t1001 (u , v) = refl
works t1010 (u , false) = refl
works t1010 (u , true) = refl
works t0110 (false , false) = refl
works t0110 (false , true) = refl
works t0110 (true , false) = refl
works t0110 (true , true) = refl
works t1100 (false , false) = refl
works t1100 (false , true) = refl
works t1100 (true , false) = refl
works t1100 (true , true) = refl

all : ∀ t → after witness t
all t = program t , works t

maximal : ∀ g → (∀ t → after g t) → Eligible g
maximal g full = admit successor-complete
   ((extend paid-clear tt ((t0101 , full t0101 , (λ ())) , ≤-refl) , tt) , λ _ ())
   (λ b _ → λ { (_ , _ , strict) → strict ((λ t e → full t , proj₂ e) , ≤-refl) })

best : Eligible witness
best = maximal witness all

-- If g could not implement a fresh test, the equal-cost witness
-- would strictly dominate it. Constructively we need only this refuter.
cannot-miss : ∀ g → Eligible g → ∀ t → ¬ (t ≡ t0011) → ¬ (¬ after g t)
cannot-miss g win t fresh no =
  Eligible.unbeaten win witness (Eligible.prime-base best)
    (paid-clear , ((λ s e → all s , proj₂ e) , ≤-refl) ,
     λ { (inc , _) → no (proj₁ (inc t (all t , fresh))) })

-- Even one immediate call to the new command must expose the old
-- hidden flip. If it preserved every old fiber then every word would.
Congruent : Command → Set
Congruent g = ∀ a b → old a ≡ old b → old (to g a) ≡ old (to g b)

closed : ∀ g → Congruent g → ∀ w a b → old a ≡ old b → run g w a ≡ run g w b
closed g stable stop a b e = e
closed g stable (prior w) a b e = closed g stable w (forward q a) (forward q b) e
closed g stable (add w) a b e = closed g stable w (to g a) (to g b) (stable a b e)

breaks : ∀ g → Eligible g → ¬ Congruent g
breaks g win stable = cannot-miss g win t0101 (λ ()) missing
  where
  missing : ¬ after g t0101
  missing (w , law) = different start
    (trans (sym (law start)) (trans (closed g stable w start (forward q start) refl)
                                  (law (forward q start))))

-- In this balanced four-state model, a permutation cannot collapse
-- the visible reading on only one fiber. Two distinct points exhaust it.
fill : (a b c : State) → ¬ (a ≡ b) → old a ≡ old b → old a ≡ old c →
       (a ≡ c) ⊎ (b ≡ c)
fill (v , false) (.v , false) (.v , _) ne refl refl = ⊥-elim (ne refl)
fill (v , true) (.v , true) (.v , _) ne refl refl = ⊥-elim (ne refl)
fill (v , false) (.v , true) (.v , false) _ refl refl = inl refl
fill (v , false) (.v , true) (.v , true) _ refl refl = inr refl
fill (v , true) (.v , false) (.v , false) _ refl refl = inr refl
fill (v , true) (.v , false) (.v , true) _ refl refl = inl refl

other : (a b c : Bool) → ¬ (a ≡ b) → ¬ (a ≡ c) → b ≡ c
other false false c n _ = ⊥-elim (n refl)
other false true false _ n = ⊥-elim (n refl)
other false true true _ _ = refl
other true true c n _ = ⊥-elim (n refl)
other true false true _ n = ⊥-elim (n refl)
other true false false _ _ = refl

view : Command → Bool → Bool → Bool
view g i j = old (to g (i , j))

module Single (g : Command) (i : Bool)
              (same : view g i false ≡ view g i true) where
  outside : ∀ j k → ¬ (i ≡ j) → ¬ (view g i false ≡ view g j k)
  outside j k n h with fill (to g (i , false)) (to g (i , true)) (to g (j , k))
    (λ e → diff (iso-to-inj g e)) same h
    where
    diff : ¬ (_≡_ {A = State} (i , false) (i , true))
    diff ()
  ... | inl e = n (cong old (iso-to-inj g e))
  ... | inr e = n (cong old (iso-to-inj g e))

  decide : (a b : Bool) → (a ≡ b) ⊎ ¬ (a ≡ b)
  decide true true = inl refl
  decide true false = inr (λ ())
  decide false true = inr (λ ())
  decide false false = inl refl

  constant : ∀ j → view g j false ≡ view g j true
  constant j with decide i j
  ... | inl refl = same
  ... | inr n = other _ _ _ (outside j false n) (outside j true n)

  stable : Congruent g
  stable (j , false) (.j , false) refl = refl
  stable (j , true) (.j , true) refl = refl
  stable (j , false) (.j , true) refl = constant j
  stable (j , true) (.j , false) refl = sym (constant j)

immediate : ∀ g → Eligible g → ∀ i → ¬ (view g i false ≡ view g i true)
immediate g win i eq = breaks g win (Single.stable g i eq)

-- Designating true as the requested readout defines a unique point
-- in each old fiber after the command has been committed.
mark : Command → Bool → Bool
mark g i = view g i true

module Selected (g : Command) (win : Eligible g) (i : Bool) where
  hit : view g i (mark g i) ≡ true
  hit with view g i false in l | view g i true in r
  ... | false | false = ⊥-elim (immediate g win i (trans l (sym r)))
  ... | false | true = r
  ... | true | false = l
  ... | true | true = r

  unique : ∀ j → view g i j ≡ true → j ≡ mark g i
  unique true pr = sym pr
  unique false pr with view g i true in r
  ... | false = refl
  ... | true = ⊥-elim (immediate g win i (trans pr (sym r)))

  distinguish : ∀ j → ¬ (view g i j ≡ view g i (flip j))
  distinguish false = immediate g win i
  distinguish true eq = immediate g win i (sym eq)

  -- Apply the earlier split result on the old two-element fiber.
  -- Full action retention is a premise of this instance.
  module R = Residual identity (λ (_ : Bool) → i) (mark g i)
  open import Wall1.TwoPins using (swap)
  motion : R.Motion
  motion = swap , (λ _ → refl) , moved _
  module Split = R.Persist.Outcome motion
  open R.Full.A using (Op)
  answer : Op → Bool
  answer op = view g i (to (fst op) (mark g i))
  separated : ¬ (answer Split.meet ≡ answer Split.apart)
  separated = distinguish _

-- The choice of a concrete command matters. Appending the old
-- involution at input preserves the full attainable test language
-- yet reverses which point receives the distinguished reading.
cancel : ∀ z → forward q (forward q z) ≡ z
cancel (v , false) = refl
cancel (v , true) = refl

hidden : Command
hidden = iso (forward q) (forward q) cancel cancel

rival = hidden then witness

adapt : Word → Word
adapt stop = stop
adapt (prior w) = prior (adapt w)
adapt (add w) = prior (add (adapt w))

same-work : ∀ w z → run rival (adapt w) z ≡ run witness w z
same-work stop z = refl
same-work (prior w) z = same-work w (forward q z)
same-work (add w) z = trans (cong (λ u → run rival (adapt w) (rotate u)) (cancel z))
                            (same-work w (rotate z))

rival-full : ∀ t → after rival t
rival-full t = adapt (program t) , λ z → trans (same-work (program t) z) (works t z)

tied : Eligible rival
tied = maximal rival rival-full

opposite : ∀ i → ¬ (mark rival i ≡ mark witness i)
opposite i ()

-- A change of coordinates can move both the command and the point.
-- Fix the old visible address convention. The selected position
-- is covariant, so its raw hidden bit need not be invariant.
point : Command → Bool → State
point g i = i , mark g i

natural : ∀ g g' → Eligible g → Eligible g' → (a : Command) →
          (∀ z → old (to a z) ≡ old z) →
          (∀ z → to g' (to a z) ≡ to a (to g z)) →
          ∀ i → to a (point g i) ≡ point g' i
natural g g' win win' a visible square i = locate (to a (point g i))
  (visible (point g i))
  (trans (cong old (square (point g i)))
         (trans (visible (to g (point g i))) (Selected.hit g win i)))
  where
  locate : ∀ z → old z ≡ i → old (to g' z) ≡ true → z ≡ point g' i
  locate (.i , j) refl yes = cong (i ,_) (Selected.unique g' win' i j yes)

-- Full observational availability alone cannot reconstruct the
-- distinguished point, even with exactly the same six yes answers.
no-profile : (decode : (Test → Bool) → Bool → Bool) →
             (∀ g → Eligible g → (available : Test → Bool) →
               (∀ t → after g t → available t ≡ true) →
               (∀ t → available t ≡ true → after g t) →
               ∀ i → decode available i ≡ mark g i) → ⊥
no-profile decode law = opposite true
  (trans (sym (law rival tied (λ _ → true) (λ _ _ → refl) (λ t _ → rival-full t) true))
              (law witness best (λ _ → true) (λ _ _ → refl) (λ t _ → all t) true))

-- Treating g as an endomorphism required to commute with the old
-- loop is a different offer class. No winner of c meets that contract.
commuting : (g : Command) → (∀ z → to g (forward q z) ≡ forward q (to g z)) →
            ¬ Eligible g
commuting g eq win = immediate g win true
  (cong old (eq start))

-- Test the two archived actions directly on the same payload, with
-- no later comparison chosen by the proof. The scalar readout is
-- the old one, immediately after the newly integrated command.
at-archive : ∀ g → Eligible g →
             ¬ (old (to g start) ≡ old (to g (forward q start)))
at-archive g win e = immediate g win true (sym e)
