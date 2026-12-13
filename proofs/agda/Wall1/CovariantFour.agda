{-# OPTIONS --safe --without-K #-}

module Wall1.CovariantFour where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.SelfContainmentGenerativity
  using (⊥; ⊥-elim; ¬_; _×_; _,_; tt; cong; sym; trans; Iso; iso; iso-to-inj; ≤-refl)
import Wall1.TwoPins
open import Wall1.OriginHandoff using (module Controls)
open import Wall1.RetainSeal using (module Archived)
open import Wall1.RetainFour
open import Wall1.Reconciliation using (reverse; _then_)
open import Wall1.Marginal using (Recoding)
open import Wall1.TwoRegimes using (Cone; module Select; module Invariance; module ReturnToOpen)
open ReturnToOpen.Next using (successor; paid-clear; successor-report; successor-complete)
open Archived using (State; forward; q; old; start)
open Iso
open _×_ using (proj₁; proj₂)

Visible : Command → Set
Visible h = ∀ z → old (to h z) ≡ old z

Commutes : Command → Set
Commutes h = ∀ z → to h (forward q z) ≡ forward q (to h z)

-- Every test other than the old reading and its complement changes
-- with the hidden bit on BOTH fibers. Its two values at hidden zero
-- therefore determine the test. This makes the test vocabulary closed
-- under all renamings of the private coordinates.
private
  Mixed : Test → Set
  Mixed t = ∀ z → read t (forward q z) ≡ Controls.flip (read t z)

  encode : Bool → Bool → Test
  encode false false = t0101
  encode false true  = t0110
  encode true false  = t1001
  encode true true   = t1010

  encoded : ∀ a b → Mixed (encode a b)
  encoded false false z = refl
  encoded false true (false , false) = refl
  encoded false true (false , true) = refl
  encoded false true (true , false) = refl
  encoded false true (true , true) = refl
  encoded true false (false , false) = refl
  encoded true false (false , true) = refl
  encoded true false (true , false) = refl
  encoded true false (true , true) = refl
  encoded true true (_ , false) = refl
  encoded true true (_ , true) = refl

  rows : (f : Bool → Bool) → ∀ v →
         read (encode (f false) (f true)) (v , false) ≡ f v
  rows f false with f false | f true
  ... | false | false = refl
  ... | false | true = refl
  ... | true | false = refl
  ... | true | true = refl
  rows f true with f false | f true
  ... | false | false = refl
  ... | false | true = refl
  ... | true | false = refl
  ... | true | true = refl

  pull-mixed : ∀ h → Commutes h → ∀ s → Mixed s → Σ Test (λ u → ∀ z → read u z ≡ read s (to h z))
  pull-mixed h comm s changes = encode (f false) (f true) , valid
    where
    f : Bool → Bool
    f v = read s (to h (v , false))
    valid : ∀ z → read (encode (f false) (f true)) z ≡ read s (to h z)
    valid (v , false) = rows f v
    valid (v , true) =
      trans (encoded (f false) (f true) (v , false))
      (trans (cong Controls.flip (rows f v))
      (trans (sym (changes (to h (v , false)))) (sym (cong (read s) (comm (v , false))))))

  pull : ∀ h → Visible h → Commutes h → ∀ t →
         Σ Test (λ u → ∀ z → read u z ≡ read t (to h z))
  pull h vis comm t0011 = t0011 , λ z → sym (vis z)
  pull h vis comm t1100 = t1100 , λ z → cong Wall1.TwoPins.flip (sym (vis z))
  pull h vis comm t0101 = pull-mixed h comm t0101 (encoded false false)
  pull h vis comm t1010 = pull-mixed h comm t1010 (encoded true true)
  pull h vis comm t1001 = pull-mixed h comm t1001 (encoded true false)
  pull h vis comm t0110 = pull-mixed h comm t0110 (encoded false true)

  recover : Bool → Bool → Bool → Test
  recover false false _ = t0011
  recover true  true  _ = t1100
  recover false true  c = encode false c
  recover true  false c = encode true c

  recognized : ∀ t → recover (read t (false , false)) (read t (false , true))
                              (read t (true , false)) ≡ t
  recognized t0011 = refl
  recognized t1100 = refl
  recognized t0101 = refl
  recognized t1010 = refl
  recognized t1001 = refl
  recognized t0110 = refl

  ext : ∀ t u → (∀ z → read t z ≡ read u z) → t ≡ u
  ext t u eq = trans (sym (recognized t)) (trans equal (recognized u))
    where
    equal : recover (read t (false , false)) (read t (false , true)) (read t (true , false))
          ≡ recover (read u (false , false)) (read u (false , true)) (read u (true , false))
    equal rewrite eq (false , false) | eq (false , true) | eq (true , false) = refl

  visible-test : ∀ t → (∀ z → read t z ≡ old z) → t ≡ t0011
  visible-test t eq = ext t t0011 eq

module Action (h : Command) (visible : Visible h) (respects : Commutes h) where

  Square : Command → Command → Set
  Square g g′ = ∀ z → to g′ (to h z) ≡ to h (to g z)

  conjugate : Command → Command
  conjugate g = reverse h then g then h

  square : ∀ g → Square g (conjugate g)
  square g z = cong (λ u → to h (to g u)) (from-to h z)

  choices : Recoding Command Command
  choices = record
    { Match = Square
    ; forward = λ g → conjugate g , square g
    ; backward = λ g′ → (h then g′ then reverse h) , λ z → sym (to-from h _) }

  private
    vis-inv : Visible (reverse h)
    vis-inv z = trans (sym (visible (from h z))) (cong old (to-from h z))

    comm-inv : Commutes (reverse h)
    comm-inv z = iso-to-inj h (trans (to-from h (forward q z))
      (sym (trans (respects (from h z)) (cong (forward q) (to-from h z)))))

  Aligned : Test → Test → Set
  Aligned t u = ∀ z → read u (to h z) ≡ read t z

  rename : ∀ t → Σ Test (Aligned t)
  rename t with pull (reverse h) vis-inv comm-inv t
  ... | u , rel = u , λ z → trans (rel (to h z)) (cong (read t) (from-to h z))

  tests : Recoding Test Test
  tests = record
    { Match = Aligned
    ; forward = rename
    ; backward = λ u → fst (pull h visible respects u) ,
                       λ z → sym (snd (pull h visible respects u) z) }

  -- Same executable word on two charts. Renaming an offer does
  -- not change how many times it invokes either operation.
  word : ∀ g g′ → Square g g′ → ∀ w z → run g′ w (to h z) ≡ run g w z
  word g g′ eq stop z = visible z
  word g g′ eq (prior w) z = trans (cong (run g′ w) (sym (respects z)))
    (word g g′ eq w (forward q z))
  word g g′ eq (add w) z = trans (cong (run g′ w) (eq z))
    (word g g′ eq w (to g z))

  module I = Invariance successor-report successor-report c c choices tests

  private
    cover : {f k : State → Bool} → (∀ z → f (to h z) ≡ k (to h z)) → ∀ z → f z ≡ k z
    cover {f} {k} p z = trans (sym (cong f (to-from h z)))
      (trans (p (from h z)) (cong k (to-from h z)))

  -- Here the recoding is an actual permutation of the six tests.
  permutation : Iso Test Test
  permutation = iso out inside rt lt
    where
    out = λ t → fst (rename t)
    inside = λ u → fst (pull h visible respects u)

    rt : ∀ u → out (inside u) ≡ u
    rt u = ext (out (inside u)) u (cover {read (out (inside u))} {read u}
      λ z → trans (snd (rename (inside u)) z) (snd (pull h visible respects u) z))

    lt : ∀ t → inside (out t) ≡ t
    lt t = ext (inside (out t)) t λ z →
      trans (snd (pull h visible respects (out t)) z) (snd (rename t) z)

  private
    prior-tests : I.Q.Same (Cone.before c) (Cone.before c)
    prior-tests t u rel = out , inside
      where
      out : t ≡ t0011 → u ≡ t0011
      out refl = visible-test u (cover {read u} {old} λ z → trans (rel z) (sym (visible z)))
      inside : u ≡ t0011 → t ≡ t0011
      inside refl = visible-test t λ z → trans (sym (rel z)) (visible z)

    new-tests : ∀ g g′ → Square g g′ → I.Q.Same (after g) (after g′)
    new-tests g g′ eq t u rel = out , inside
      where
      out : after g t → after g′ u
      out (w , ok) = w , cover {run g′ w} {read u} λ z →
        trans (word g g′ eq w z) (trans (ok z) (sym (rel z)))
      inside : after g′ u → after g t
      inside (w , ok) = w , λ z →
        trans (sym (word g g′ eq w z)) (trans (ok (to h z)) (rel z))

  bridge : I.Bridge
  bridge = record
    { complete = (λ s → s) , (λ s → s)
    ; clear = (λ s → s) , (λ s → s)
    ; admissible = λ _ _ _ → (λ a → a) , (λ a → a)
    ; payable = λ _ _ _ → (λ a → a) , (λ a → a)
    ; connected = λ _ _ _ → (λ a → a) , (λ a → a)
    ; parts = λ _ _ _ _ _ _ → (λ a → a) , (λ a → a)
    ; old = prior-tests
    ; new = new-tests
    ; cost = λ _ _ _ → refl
    ; threshold = λ _ _ → (λ a → a) , (λ a → a) }

  module Law = I.Transport bridge
  open Law public using (gain; better; eligible)

  again : ∀ g → Rule.Eligible g → Rule.Eligible (conjugate g)
  again g = proj₁ (eligible g (conjugate g) (square g))

  transported : ∀ g g′ → Rule.Eligible g → Square g g′ →
                ∀ i → to h (point g i) ≡ point g′ i
  transported g g′ win eq = natural g g′ win (proj₁ (eligible g g′ eq) win) h visible eq

  -- Incomparability of strict ranks, even when both proposals are
  -- compared in the original cone. Their gain predicates are carried
  -- along the renaming by Law.gain.
  ties : ∀ g → Rule.Eligible g →
         ¬ Rule.Better g (conjugate g) × ¬ Rule.Better (conjugate g) g
  ties g win =
    Rule.Eligible.unbeaten (again g win) g (Rule.Eligible.prime-base win) ,
    Rule.Eligible.unbeaten win (conjugate g) (Rule.Eligible.prime-base (again g win))

  -- An old symmetry that preserves the chosen command fixes the
  -- marked point in each fiber. It also fixes its unique partner.
  trivial : ∀ g → Rule.Eligible g → Square g g → ∀ z → to h z ≡ z
  trivial g win eq (i , j) = pair (mark g i) (transported g g win eq i) j
    where
    pair : ∀ t → to h (i , t) ≡ (i , t) → ∀ k → to h (i , k) ≡ (i , k)
    pair false fixed false = fixed
    pair true fixed true = fixed
    pair false fixed true = trans (respects (i , false)) (cong (forward q) fixed)
    pair true fixed false = trans (respects (i , true)) (cong (forward q) fixed)

module Flip = Action hidden (λ _ → refl) (λ _ → refl)

sibling : Command
sibling = Flip.conjugate witness

sibling-wins : Rule.Eligible sibling
sibling-wins = Flip.again witness best

-- The full hidden flip exchanges the two possible marks for
-- EVERY eligible command, not only the exhibited best pair.
changed : ∀ g → Rule.Eligible g → ∀ i → ¬ (mark (Flip.conjugate g) i ≡ mark g i)
changed g win i p = moved (mark g i)
  (trans (cong proj₂ (Flip.transported g (Flip.conjugate g) win (Flip.square g) i)) p)
  where
  moved : ∀ b → ¬ (Controls.flip b ≡ b)
  moved false ()
  moved true ()

-- Restrict the field BEFORE selection. Simply deleting every original
-- winner would tell us nothing about eligibility among the survivors.
module Rigid where
  Allowed = Σ Command Commutes

  restricted : Cone successor
  restricted = record c
    { X = Allowed ; offer = λ g → Cone.offer c (fst g) ; Part = λ _ _ → ⊥
    ; after = λ g → after (fst g) ; weakening = λ g → Cone.weakening c (fst g)
    ; burden = λ g → Cone.burden c (fst g) }

  module Choice = Select successor-report restricted

  blind : ∀ g → Commutes g → ∀ w z → run g w (forward q z) ≡ run g w z
  blind g fixed stop z = refl
  blind g fixed (prior w) z = blind g fixed w (forward q z)
  blind g fixed (add w) z = trans (cong (run g w) (fixed z)) (blind g fixed w (to g z))

  no-exposure : ∀ g t → Cone.after restricted g t → ∀ z → read t (forward q z) ≡ read t z
  no-exposure (g , fixed) t (w , law) z = trans (sym (law (forward q z)))
    (trans (blind g fixed w z) (law z))

  -- The old reading 0011 leaves exactly one other balanced reading
  -- respecting the hidden flip. A visible-bit flip realizes it.
  invert : State → State
  invert (i , j) = Wall1.TwoPins.flip i , j

  twice : ∀ z → invert (invert z) ≡ z
  twice (false , j) = refl
  twice (true , j) = refl

  offer : Allowed
  offer = iso invert invert twice twice , λ _ → refl

  only : ∀ t → (read t (forward q start) ≡ read t start) →
         ¬ (t ≡ t0011) → t ≡ t1100
  only t0011 _ no = ⊥-elim (no refl)
  only t1100 _ _ = refl
  only t0101 ()
  only t1010 ()
  only t1001 ()
  only t0110 ()

  gained : Cone.delta restricted offer t1100
  gained = (add stop , (λ _ → refl)) , λ ()

  covers : ∀ g t → Cone.delta restricted g t → Cone.delta restricted offer t
  covers g t (a , fresh) with only t (no-exposure g t a start) fresh
  ... | refl = gained

  wins : Choice.Eligible offer
  wins = Choice.admit successor-complete
    ((Choice.extend paid-clear tt ((t1100 , gained) , ≤-refl) , tt) , (λ _ ()))
    (λ g _ → λ { (_ , _ , strict) → strict (covers g , ≤-refl) })
