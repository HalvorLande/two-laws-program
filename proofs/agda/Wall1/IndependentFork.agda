{-# OPTIONS --safe --without-K #-}

module Wall1.IndependentFork where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (suc)
open import Agda.Builtin.Bool using (Bool)
open import Agda.Builtin.Sigma using (_,_)
open import LawV2.SelfContainmentGenerativity
  using (⊥; ¬_; ⊤; tt; _,_; inl; inr; cong; sym; trans; Iso; iso; iso-to-inj; fzero)
open import Wall1.Commitment
  using (System; Strict; Recoding; module Reach; module Observation; module Requests)
open System
open Reach using (Steps; stop; step; persist)
open Iso

-- Isolate the private choices. Nothing in this system reads both bits,
-- identifies their coordinates, or writes to a common public signal.
data Site : Set where L R : Site

record Context : Set where
  constructor local
  field
    owner : Site
    seal : Bool
open Context public

Position : Context → Set
Position _ = Bool

pin : (c : Context) → Position c
pin = seal

data Cell : Set where
  free : Cell
  locked : Bool → Cell

record World : Set where
  constructor world
  field left right : Cell
open World

cell : World → Site → Cell
cell h L = left h
cell h R = right h

Retained : World → Context → Set
Retained h c = cell h (owner c) ≡ locked (pin c)

Vacant : Cell → Set
Vacant free = ⊤
Vacant (locked _) = ⊥

arena : System
H arena = World
Offer arena _ = Context
Legal arena h c = Vacant (cell h (owner c))
decide arena h c with cell h (owner c)
... | free = inl tt
... | locked _ = inr (λ p → p)
I arena h (local L x , _) = world (locked x) (right h)
I arena h (local R y , _) = world (left h) (locked y)
Fact arena = Context
Holds arena = Retained
keep arena h (local L _ , _) (local R _) p = p
keep arena h (local R _ , _) (local L _) p = p
keep arena (world free _) (local L _ , _) (local L _) ()
keep arena (world _ free) (local R _ , _) (local R _) ()
keep arena (world (locked _) _) (local L _ , ()) (local L _) _
keep arena (world _ (locked _)) (local R _ , ()) (local R _) _

strict : Strict arena
strict (world free _) (local L x , _) = local L x , refl , (λ ())
strict (world _ free) (local R y , _) = local R y , refl , (λ ())
strict (world (locked _) _) (local L _ , ())
strict (world _ (locked _)) (local R _ , ())

-- All four pairs are possible in either order. The final world is
-- definitionally the same, even though the derivations differ.
initial : World
initial = world free free

prepared : Bool → Bool → World
prepared x y = world (locked x) (locked y)

left-first right-first : ∀ x y → Steps arena 2 initial (prepared x y)
left-first x y = step (local L x , tt) (step (local R y , tt) stop)
right-first x y = step (local R y , tt) (step (local L x , tt) stop)

first-site : ∀ {n h k} → Steps arena (suc n) h k → Site
first-site (step (c , _) _) = owner c

different-orders : ∀ x y → ¬ (left-first x y ≡ right-first x y)
different-orders x y p = apart (cong first-site p)
  where
  apart : ¬ (L ≡ R)
  apart ()

retained : ∀ {n h k} (c : Context) → Steps arena n h k → Retained h c → Retained k c
retained c t = persist t c

left-retained : ∀ {x y n k} → Steps arena n (prepared x y) k → Retained k (local L x)
left-retained {x} t = persist t (local L x) refl

right-retained : ∀ {x y n k} → Steps arena n (prepared x y) k → Retained k (local R y)
right-retained {y = y} t = persist t (local R y) refl

unique-pin : ∀ {h i x y} → Retained h (local i x) → Retained h (local i y) → x ≡ y
unique-pin p q = inject (trans (sym p) q)
  where
  inject : ∀ {a b} → locked a ≡ locked b → a ≡ b
  inject refl = refl

no-return : ∀ {n m h k} → Steps arena (suc n) h k → ¬ Steps arena m k h
no-return = Reach.irreversible strict

module Obs = Observation arena

private
  empty : Obs.Finite initial
  Obs.Finite.count empty = 0
  Obs.Finite.mark empty ()
  Obs.Finite.separate empty {()}
  Obs.Finite.present empty ()
  Obs.Finite.covers empty (local L _) ()
  Obs.Finite.covers empty (local R _) ()

  single : ∀ {h} (c : Context) → Retained h c → (∀ d → Retained h d → c ≡ d) → Obs.Finite h
  Obs.Finite.count (single c p u) = 1
  Obs.Finite.mark (single c p u) _ = c
  Obs.Finite.separate (single c p u) {fzero} {fzero} _ = refl
  Obs.Finite.present (single c p u) _ = p
  Obs.Finite.covers (single c p u) d q = fzero , u d q

no-recoded-return : ∀ {n h k} → Steps arena (suc n) h k →
  (r : Recoding arena arena) → ¬ (to (Recoding.state r) k ≡ h)
no-recoded-return {h = world free free} t = Obs.no-return strict t empty
no-recoded-return {h = world (locked x) free} t = Obs.no-return strict t
  (single (local L x) refl λ { (local L _) refl → refl ; (local R _) () })
no-recoded-return {h = world free (locked y)} t = Obs.no-return strict t
  (single (local R y) refl λ { (local R _) refl → refl ; (local L _) () })
no-recoded-return {h = world (locked _) (locked _)} (step (local L _ , ()) _)
no-recoded-return {h = world (locked _) (locked _)} (step (local R _ , ()) _)

-- Independent bijections act on the complete protocol, including
-- rejected submissions and all retained facts.
module Rename (e : Site → Iso Bool Bool) where
  rename : Context → Context
  rename (local i b) = local i (to (e i) b)

  unrename : Context → Context
  unrename (local i b) = local i (from (e i) b)

  contexts : Iso Context Context
  contexts = iso rename unrename
    (λ { (local i b) → cong (local i) (to-from (e i) b) })
    (λ { (local i b) → cong (local i) (from-to (e i) b) })

  cells : Site → Iso Cell Cell
  to (cells i) free = free
  to (cells i) (locked x) = locked (to (e i) x)
  from (cells i) free = free
  from (cells i) (locked x) = locked (from (e i) x)
  to-from (cells i) free = refl
  to-from (cells i) (locked x) = cong locked (to-from (e i) x)
  from-to (cells i) free = refl
  from-to (cells i) (locked x) = cong locked (from-to (e i) x)

  image : World → World
  image h = world (to (cells L) (left h)) (to (cells R) (right h))

  prepared-square : ∀ x y → image (prepared x y) ≡ prepared (to (e L) x) (to (e R) y)
  prepared-square x y = refl

  pair : ∀ {a b x y} → a ≡ x → b ≡ y → world a b ≡ world x y
  pair refl refl = refl

  vacancy : ∀ h i → Iso (Vacant (cell h i)) (Vacant (cell (image h) i))
  vacancy (world free _) L = iso (λ p → p) (λ p → p) (λ _ → refl) (λ _ → refl)
  vacancy (world _ free) R = iso (λ p → p) (λ p → p) (λ _ → refl) (λ _ → refl)
  vacancy (world (locked _) _) L = iso (λ ()) (λ ()) (λ ()) (λ ())
  vacancy (world _ (locked _)) R = iso (λ ()) (λ ()) (λ ()) (λ ())

  join : ∀ {h i x y} {p q : Vacant (cell h i)} → x ≡ y → p ≡ q →
    _≡_ {A = A arena h} (local i x , p) (local i y , q)
  join refl refl = refl

  acts : (h : World) → Iso (A arena h) (A arena (image h))
  to (acts h) (local i x , p) = local i (to (e i) x) , to (vacancy h i) p
  from (acts h) (local i x , p) = local i (from (e i) x) , from (vacancy h i) p
  to-from (acts h) (local i x , p) =
    join {image h} {i} (to-from (e i) x) (to-from (vacancy h i) p)
  from-to (acts h) (local i x , p) =
    join {h} {i} (from-to (e i) x) (from-to (vacancy h i) p)

  open Recoding

  recoding : Recoding arena arena
  state recoding = iso image (λ h → world (from (cells L) (left h)) (from (cells R) (right h)))
    (λ h → pair (to-from (cells L) (left h)) (to-from (cells R) (right h)))
    (λ h → pair (from-to (cells L) (left h)) (from-to (cells R) (right h)))
  act recoding = acts
  square recoding h (local L _ , _) = refl
  square recoding h (local R _ , _) = refl
  facts recoding = contexts
  preserve recoding h (local L _) = cong (to (cells L))
  preserve recoding h (local R _) = cong (to (cells R))
  reflect recoding h (local L _) = iso-to-inj (cells L)
  reflect recoding h (local R _) = iso-to-inj (cells R)

  module Check = Requests recoding (λ h → contexts) (λ h a → refl)
