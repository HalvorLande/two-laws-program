{-# OPTIONS --safe --without-K #-}

module Wall1.GuardedFork where

-- Filter the earlier two-cell system by a single compatibility test.
-- Either owner can commit either value first. The test is decidable
-- at the current pair and reads the already announced value, if any.
open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.SelfContainmentGenerativity
  using (⊥; ¬_; ⊤; tt; _×_; _,_; inl; inr; sym; trans; cong; Iso; iso-to-inj)
open import Wall1.Marginal using (Dec)
open import Wall1.Commitment using (System; Strict; module Reach)
open import Wall1.IndependentFork
open import Wall1.LocalExtension using (Local; module Fork)
open import Wall1.PromiseMenu using (module Program; module OneQuestion)
import Wall1.PrivateFrames as Relay
import Wall1.TwoPins as Two
open System

Compatible : World → Set
Compatible (world (locked z) (locked y)) = z ≡ y
Compatible _ = ⊤

compatible? : (w : World) → Dec (Compatible w)
compatible? (world free _) = inl tt
compatible? (world (locked _) free) = inl tt
compatible? (world (locked false) (locked false)) = inl refl
compatible? (world (locked true) (locked true)) = inl refl
compatible? (world (locked false) (locked true)) = inr (λ ())
compatible? (world (locked true) (locked false)) = inr (λ ())

-- The test is invariant under simultaneous changes of the shared
-- address convention. A recoding that moves just one side need not be.
module RenameBoth (b : Iso Bool Bool) where
  module R = Rename (λ _ → b)
  forward : (w : World) → Compatible w → Compatible (R.image w)
  forward (world free _) p = tt
  forward (world (locked _) free) p = tt
  forward (world (locked z) (locked y)) p = cong (Iso.to b) p

  backward : (w : World) → Compatible (R.image w) → Compatible w
  backward (world free _) p = tt
  backward (world (locked _) free) p = tt
  backward (world (locked z) (locked y)) p = iso-to-inj b p

State = Σ World Compatible

write : World → Context → World
write (world _ r) (local L z) = world (locked z) r
write (world l _) (local R y) = world l (locked y)

Permit : World → Context → Set
Permit w c = Legal arena w c × Compatible (write w c)

check : (w : World) (c : Context) → Dec (Permit w c)
check w c with decide arena w c | compatible? (write w c)
... | inl p | inl q = inl (p , q)
... | inr n | _ = inr (λ { (p , _) → n p })
... | _ | inr n = inr (λ { (_ , q) → n q })

guarded : System
H guarded = State
Offer guarded _ = Context
Legal guarded (w , _) = Permit w
decide guarded (w , _) = check w
I guarded (w , _) (c , p , q) = write w c , q
Fact guarded = Context
Holds guarded (w , _) = Retained w
keep guarded (w , _) (local L z , p , q) = keep arena w (local L z , p)
keep guarded (w , _) (local R y , p , q) = keep arena w (local R y , p)

productive : Strict guarded
productive (w , _) (local L z , p , q) = strict w (local L z , p)
productive (w , _) (local R y , p , q) = strict w (local R y , p)

start : State
start = initial , tt
promised chosen : Bool → State
promised z = Fork.sent z , tt
chosen y = Fork.marked y , tt
joint : Bool → State
joint z = prepared z z , refl

promise-first : ∀ z → Reach.Steps guarded 1 start (promised z)
promise-first z = Reach.step (local L z , tt , tt) Reach.stop

choice-first : ∀ y → Reach.Steps guarded 1 start (chosen y)
choice-first y = Reach.step (local R y , tt , tt) Reach.stop

complete-promise : ∀ z → Reach.Steps guarded 1 (promised z) (joint z)
complete-promise z = Reach.step (local R z , tt , refl) Reach.stop

complete-choice : ∀ y → Reach.Steps guarded 1 (chosen y) (joint y)
complete-choice y = Reach.step (local L y , tt , refl) Reach.stop

aligned : ∀ h z y → Holds guarded h (local L z) → Holds guarded h (local R y) → z ≡ y
aligned (world free _ , _) _ _ ()
aligned (world (locked _) free , _) _ _ _ ()
aligned (world (locked _) (locked _) , p) _ _ refl refl = p

-- This excludes *any* future common realization of the two facts.
blocked : ∀ z → ¬ Σ State (λ h →
             Holds guarded h (local L z) × Holds guarded h (local R (Two.flip z)))
blocked z (h , a , b) = Two.moved z (sym (aligned h z (Two.flip z) a b))

-- This is locally executable on the visible pair. At a fixed state
-- after marking the address is available to the validator.
sender : Local guarded
Local.View sender = World
Local.Command sender = Bool
Local.see sender = fst
Local.enabled sender w z = Permit w (local L z)
Local.update sender w z = write w (local L z)
Local.issue sender _ z p = local L z , p
Local.correct sender _ z p = refl

module Order = Program sender (local L) (λ z h k p q → trans (sym (cong (λ w → cell w L) p)) q)

matching : (y : Bool) → Order.Success (chosen y) y
matching y = Order.witness (y ∷ []) (joint y) (Local.act (tt , refl) Local.end) refl

only : (y z : Bool) → Order.Success (chosen y) z → z ≡ y
only y z w = aligned (final w) z y (established w) (keeps w (local R y) refl)
  where open Order.Success

module Revealed = Order.Disclosure chosen matching only

module At (x y : Bool) where
  module A = Order.At x y (chosen y) (local R y) refl
    (λ h f → Holds guarded h (local L (Iso.to f x)))
    (λ z h p q → Relay.relay x y ,
      trans q (cong locked (trans (aligned h z y q p) (sym (Relay.hits x y)))) ,
      trans (Relay.hits x y) (sym (aligned h z y q p)))

  no-second : ¬ A.M.Split
  no-second s with A.M.Split.apart s | A.M.Split.misses s
  ... | .(Relay.relay x y) , _ , z , w , refl | miss = miss (Relay.hits x y)

-- In this model just checking address true recovers the private bit.
approved : World → Bool
approved w with check w (local L true)
... | inl _ = true
... | inr _ = false

positive : ∀ y → approved (Fork.marked y) ≡ true → true ≡ y
positive false ()
positive true p = refl

module Read = OneQuestion Fork.marked approved refl positive
