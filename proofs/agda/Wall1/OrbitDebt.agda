{-# OPTIONS --safe --without-K #-}

module Wall1.OrbitDebt where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import LawV2.SelfContainmentGenerativity
  using (¬_; _×_; _,_; cong; sym; trans; Iso; ActivationKind; LiveCL5Debt; live-cl5)
open Iso using (to)
open import Wall1.RetainSeal using (module Archived)
open Archived using (State; forward; q; old)
open import Wall1.TwoPins using (flip)
open import Wall1.RetainFour using
  (Command; module Rule; witness; best; rival; tied; Word; stop; prior; add; run)
open import Wall1.TwoRegimes using (Agenda; Proposal)
open import Wall1.OrbitHistory using (xor; code; hidden-step; recurrence)
open import Wall1.OriginHandoff using (module Controls)

-- A client loses both the concrete winning command and the starting
-- state. Only after storage does the client request a finite q/g word.
-- The answer is the old visible bit at the end of that word, starting
-- again at the saved state. No other correlated input survives.

record Input : Set where
  constructor at
  field
    command : Command
    won     : Rule.Eligible command
    start   : State

answer : Input → Word → Bool
answer (at g _ z) w = run g w z

record Triple : Set where
  constructor bits
  field a b c : Bool

three : Command → State → Triple
three g z = bits (old z) (old (to g z)) (old (to g (to g z)))

save : Input → Triple
save (at g _ z) = three g z

-- Two actual winners jointly realize all eight packets. These are
-- concrete old-interface examples, with no assumption of free input
-- to a parity oracle.
sample : Triple → Input
sample (bits false false false) = at rival tied (false , true)
sample (bits false false true)  = at witness best (false , false)
sample (bits false true  false) = at witness best (false , true)
sample (bits false true  true)  = at rival tied (false , false)
sample (bits true  false false) = at witness best (true , false)
sample (bits true  false true)  = at rival tied (true , true)
sample (bits true  true  false) = at rival tied (true , false)
sample (bits true  true  true)  = at witness best (true , true)

onto : ∀ t → save (sample t) ≡ t
onto (bits false false false) = refl
onto (bits false false true)  = refl
onto (bits false true  false) = refl
onto (bits false true  true)  = refl
onto (bits true  false false) = refl
onto (bits true  false true)  = refl
onto (bits true  true  false) = refl
onto (bits true  true  true)  = refl

private
  bits-equal : ∀ {a b c a′ b′ c′} → a ≡ a′ → b ≡ b′ → c ≡ c′ →
               bits a b c ≡ bits a′ b′ c′
  bits-equal refl refl refl = refl

-- Any exact replay protocol must retain a copy of the eight packets.
-- This argument uses just three requests. It assumes no restrictions
-- on how the reader subsequently processes the retained record.
module Lower {R : Set} (store : Input → R) (read : R → Word → Bool)
             (correct : ∀ i w → read (store i) w ≡ answer i w) where
  unpack : R → Triple
  unpack r = bits (read r stop) (read r (add stop)) (read r (add (add stop)))

  recover : ∀ i → unpack (store i) ≡ save i
  recover i@(at _ _ _) =
    bits-equal (correct i stop) (correct i (add stop)) (correct i (add (add stop)))

  retract : ∀ t → unpack (store (sample t)) ≡ t
  retract t = trans (recover (sample t)) (onto t)

-- Two fixed updates suffice on the replay side.
rotate invert : Triple → Triple
rotate (bits a b c) = bits b c a
invert (bits a b c) = bits a (flip b) (flip c)

private
  cancel : ∀ a b e → xor b (xor (xor a (xor b e)) e) ≡ a
  cancel false false false = refl
  cancel false false true = refl
  cancel false true false = refl
  cancel false true true = refl
  cancel true false false = refl
  cancel true false true = refl
  cancel true true false = refl
  cancel true true true = refl

  flips : ∀ a b e → xor a (xor (Controls.flip b) e) ≡ flip (xor a (xor b e))
  flips false false false = refl
  flips false false true = refl
  flips false true false = refl
  flips false true true = refl
  flips true false false = refl
  flips true false true = refl
  flips true true false = refl
  flips true true true = refl

  agrees : ∀ b → Controls.flip b ≡ flip b
  agrees false = refl
  agrees true = refl

module Dynamics (g : Command) (ok : Rule.Eligible g) where
  next : ∀ z → three g (to g z) ≡ rotate (three g z)
  next z = bits-equal refl refl (trans (recurrence g ok (to g z))
    (trans (cong (λ c → xor (old (to g z)) (xor c (code g))) (recurrence g ok z))
           (cancel (old z) (old (to g z)) (code g))))

  prior-step : ∀ z → three g (forward q z) ≡ invert (three g z)
  prior-step z = bits-equal refl (trans changes (agrees _))
    (trans (recurrence g ok (forward q z))
      (trans (cong (λ b → xor (old z) (xor b (code g))) changes)
        (trans (flips (old z) (old (to g z)) (code g))
               (sym (cong flip (recurrence g ok z))))))
    where
    changes = cong _×_.proj₂ (hidden-step g ok z)

-- The word can itself be compiled before seeing the packet.
data Literal : Set where
  A B C ¬A ¬B ¬C : Literal

eval : Literal → Triple → Bool
eval A  t = Triple.a t
eval B  t = Triple.b t
eval C  t = Triple.c t
eval ¬A t = flip (Triple.a t)
eval ¬B t = flip (Triple.b t)
eval ¬C t = flip (Triple.c t)

private
  shift toggle : Literal → Literal
  shift A = B
  shift B = C
  shift C = A
  shift ¬A = ¬B
  shift ¬B = ¬C
  shift ¬C = ¬A
  toggle A = A
  toggle B = ¬B
  toggle C = ¬C
  toggle ¬A = ¬A
  toggle ¬B = B
  toggle ¬C = C

  rotated : ∀ l t → eval (shift l) t ≡ eval l (rotate t)
  rotated A t = refl
  rotated B t = refl
  rotated C t = refl
  rotated ¬A t = refl
  rotated ¬B t = refl
  rotated ¬C t = refl

  twice : ∀ b → b ≡ flip (flip b)
  twice false = refl
  twice true = refl

  inverted : ∀ l t → eval (toggle l) t ≡ eval l (invert t)
  inverted A t = refl
  inverted B t = refl
  inverted C t = refl
  inverted ¬A t = refl
  inverted ¬B t = twice _
  inverted ¬C t = twice _

compile : Word → Literal
compile stop = A
compile (prior w) = toggle (compile w)
compile (add w) = shift (compile w)

word : Literal → Word
word A = stop
word B = add stop
word C = add (add stop)
word ¬A = add (prior (add (add stop)))
word ¬B = prior (add stop)
word ¬C = prior (add (add stop))

spells : ∀ l → compile (word l) ≡ l
spells A = refl
spells B = refl
spells C = refl
spells ¬A = refl
spells ¬B = refl
spells ¬C = refl

-- The stored responses and the compiled program suffice independently
-- of the hidden states, command names and representatives chosen.
correct : ∀ i w → eval (compile w) (save i) ≡ answer i w
correct (at g ok z) stop = refl
correct (at g ok z) (prior w) =
  trans (inverted (compile w) (three g z))
    (trans (cong (eval (compile w)) (sym (Dynamics.prior-step g ok z)))
           (correct (at g ok (forward q z)) w))
correct (at g ok z) (add w) =
  trans (rotated (compile w) (three g z))
    (trans (cong (eval (compile w)) (sym (Dynamics.next g ok z)))
           (correct (at g ok (to g z)) w))

-- Conversely, word summaries need six values if produced before any
-- data from the winning command and state arrive.
module QueryLower {R : Set} (store : Word → R) (read : R → Input → Bool)
                  (ok : ∀ i w → read (store w) i ≡ answer i w) where
  private
    row : Bool → Bool → Bool → Literal
    row false false false = A
    row false true  false = B
    row false false true  = C
    row true  true  true  = ¬A
    row true  false true  = ¬B
    row true  true  false = ¬C
    row _ _ _ = A

    x = bits false false false
    y = bits false true  false
    z = bits false false true

    name : ∀ l → row (eval l x) (eval l y) (eval l z) ≡ l
    name A = refl
    name B = refl
    name C = refl
    name ¬A = refl
    name ¬B = refl
    name ¬C = refl

    test : ∀ w t → read (store w) (sample t) ≡ eval (compile w) t
    test w t = trans (ok (sample t) w)
      (trans (sym (correct (sample t) w)) (cong (eval (compile w)) (onto t)))

  unpack : R → Literal
  unpack k = row (read k (sample x)) (read k (sample y)) (read k (sample z))

  recover : ∀ w → unpack (store w) ≡ compile w
  recover w rewrite test w x | test w y | test w z = name (compile w)

  retract : ∀ l → unpack (store (word l)) ≡ l
  retract l = trans (recover (word l)) (spells l)

-- Scope: the agenda admits every finite word as a replay request.
-- The old receiver can case-split the three public bits and the six
-- compiled query names. The program is supplied at each request.
-- No access to the hidden bit as a field of the original interface,
-- and no requirement to internalize the compiler, is assumed.
module Replay (classify : Word → ActivationKind) where
  Delivered : Word → Set
  Delivered w = Σ Literal (λ l → ∀ i → eval l (save i) ≡ answer i w)

  ledger : Agenda
  ledger = record
    { Question = Word ; kind = classify ; Old = Delivered
    ; Missing = λ w → ¬ Delivered w ; exclusive = λ _ yes no → no yes }

  clear : Agenda.Clear ledger
  clear w = compile w , λ i → correct i w

  no-debt : ∀ p → ¬ LiveCL5Debt (Proposal.guard {ledger} p)
  no-debt p (live-cl5 w _ underivable) = underivable (clear w)

-- Stronger contract. The prefix is discarded before either the suffix
-- or the input arrives. Here prior and add put q and g at the *front*.
append : Word → Word → Word
append stop u = u
append (prior w) u = prior (append w u)
append (add w) u = add (append w u)

append-g : Word → Word
append-g w = append w (add stop)

-- compile stop and compile (prior stop) both reduce to A. Appending g
-- to these indistinguishable final queries separates them on one input.
append-conflict : ¬ (answer (sample (bits false false false)) (append-g stop) ≡
                     answer (sample (bits false false false)) (append-g (prior stop)))
append-conflict ()

-- A rotation and an even complement mask. The first two signs determine
-- the third. Appending q toggles the second sign, appending g rotates
-- the mask and advances the rotation.
data Rotation : Set where
  zero one two : Rotation

record Summary : Set where
  constructor frame
  field
    rotation : Rotation
    sign₁ sign₂ : Bool

private
  advance : Rotation → Rotation
  advance zero = one
  advance one = two
  advance two = zero

  turn : Rotation → Triple → Triple
  turn zero t = t
  turn one t = rotate t
  turn two t = rotate (rotate t)

  mask : Bool → Bool → Triple → Triple
  mask p s (bits a b c) = bits (xor p a) (xor s b) (xor (xor p s) c)

  turn-step : ∀ r t → turn (advance r) t ≡ rotate (turn r t)
  turn-step zero t = refl
  turn-step one t = refl
  turn-step two t = refl

  rotate-mask : ∀ p s t → mask s (xor p s) (rotate t) ≡ rotate (mask p s t)
  rotate-mask false false t = refl
  rotate-mask false true  t = refl
  rotate-mask true  false t = refl
  rotate-mask true  true  t = refl

  invert-mask : ∀ p s t → mask p (flip s) t ≡ invert (mask p s t)
  invert-mask false false t = refl
  invert-mask false true  t = bits-equal refl (twice _) (twice _)
  invert-mask true  false t = bits-equal refl refl (twice _)
  invert-mask true  true  t = bits-equal refl (twice _) refl

transform : Summary → Triple → Triple
transform (frame r p s) t = mask p s (turn r t)

resume : Summary → Word → Summary
resume f stop = f
resume (frame r p s) (prior w) = resume (frame r p (flip s)) w
resume (frame r p s) (add w) = resume (frame (advance r) s (xor p s)) w

summarize : Word → Summary
summarize = resume (frame zero false false)

private
  compose : ∀ f w u → resume (resume f w) u ≡ resume f (append w u)
  compose f stop u = refl
  compose (frame r p s) (prior w) u = compose (frame r p (flip s)) w u
  compose (frame r p s) (add w) u = compose (frame (advance r) s (xor p s)) w u

  simulate : ∀ f w t → Triple.a (transform (resume f w) t) ≡
                       eval (compile w) (transform f t)
  simulate f stop t = refl
  simulate (frame r p s) (prior w) t =
    trans (simulate (frame r p (flip s)) w t)
      (trans (cong (eval (compile w)) (invert-mask p s (turn r t)))
             (sym (inverted (compile w) (mask p s (turn r t)))))
  simulate (frame r p s) (add w) t =
    trans (simulate (frame (advance r) s (xor p s)) w t)
      (trans (cong (eval (compile w))
        (trans (cong (mask s (xor p s)) (turn-step r t)) (rotate-mask p s (turn r t))))
        (sym (rotated (compile w) (mask p s (turn r t)))))

extends : ∀ w u → resume (summarize w) u ≡ summarize (append w u)
extends = compose (frame zero false false)

respond : Summary → Word → Input → Bool
respond f u i = Triple.a (transform (resume f u) (save i))

summary-correct : ∀ w u i → respond (summarize w) u i ≡ answer i (append w u)
summary-correct w u i =
  trans (cong (λ f → Triple.a (transform f (save i))) (extends w u))
    (trans (simulate (frame zero false false) (append w u) (save i))
           (correct i (append w u)))

-- Every rotation and every even mask occur. Generate pure masks by
-- conjugating q by powers of g.
private
  orient : Rotation → Word
  orient zero = stop
  orient one = add stop
  orient two = add (add stop)

  signs : Bool → Bool → Word
  signs false false = stop
  signs false true  = prior stop
  signs true  false = add (prior (add (add stop)))
  signs true  true  = add (add (prior (add stop)))

representative : Summary → Word
representative (frame r p s) = append (orient r) (signs p s)

realize : ∀ f → summarize (representative f) ≡ f
realize (frame zero false false) = refl
realize (frame zero false true) = refl
realize (frame zero true false) = refl
realize (frame zero true true) = refl
realize (frame one false false) = refl
realize (frame one false true) = refl
realize (frame one true false) = refl
realize (frame one true true) = refl
realize (frame two false false) = refl
realize (frame two false true) = refl
realize (frame two true false) = refl
realize (frame two true true) = refl

-- Four replies suffice to reconstruct the entire transformation.
-- At 000 the empty suffix and g reveal its first and second signs.
-- Changing only bit two or three detects the rotation at the empty suffix.
private
  x₀ = sample (bits false false false)
  x₁ = sample (bits false true false)
  x₂ = sample (bits false false true)

  identify : Bool → Bool → Bool → Bool → Summary
  identify a b c d with xor a b | xor a c
  ... | true  | _     = frame one a d
  ... | false | true  = frame two a d
  ... | false | false = frame zero a d

  four : (Word → Input → Bool) → Summary
  four view = identify (view stop x₀) (view stop x₁) (view stop x₂) (view (add stop) x₀)

  distinguish : ∀ f → four (respond f) ≡ f
  distinguish (frame zero false false) = refl
  distinguish (frame zero false true) = refl
  distinguish (frame zero true false) = refl
  distinguish (frame zero true true) = refl
  distinguish (frame one false false) = refl
  distinguish (frame one false true) = refl
  distinguish (frame one true false) = refl
  distinguish (frame one true true) = refl
  distinguish (frame two false false) = refl
  distinguish (frame two false true) = refl
  distinguish (frame two true false) = refl
  distinguish (frame two true true) = refl

-- No transition or group structure is required of a competing store.
-- Only stopping now or adding one g need be supported.
module PrefixLower {R : Set} (store : Word → R) (now later : R → Input → Bool)
                   (here : ∀ w i → now (store w) i ≡ answer i w)
                   (next : ∀ w i → later (store w) i ≡ answer i (append-g w)) where
  private
    empty-end : ∀ w → append w stop ≡ w
    empty-end stop = refl
    empty-end (prior w) = cong prior (empty-end w)
    empty-end (add w) = cong add (empty-end w)

    agrees-now : ∀ w i → now (store w) i ≡ respond (summarize w) stop i
    agrees-now w i = trans (here w i)
      (sym (trans (summary-correct w stop i) (cong (answer i) (empty-end w))))

    agrees-next : ∀ w i → later (store w) i ≡ respond (summarize w) (add stop) i
    agrees-next w i = trans (next w i) (sym (summary-correct w (add stop) i))

  unpack : R → Summary
  unpack r = identify (now r x₀) (now r x₁) (now r x₂) (later r x₀)

  recover : ∀ w → unpack (store w) ≡ summarize w
  recover w rewrite agrees-now w x₀ | agrees-now w x₁ |
                    agrees-now w x₂ | agrees-next w x₀ = distinguish (summarize w)

  retract : ∀ f → unpack (store (representative f)) ≡ f
  retract f = trans (recover (representative f)) (realize f)

-- Activation is deliberately a parameter. The collision is an
-- information obstruction. It supplies no evidence that this observer
-- is required or classified contextual by the originating grammar.
module Extension (Code : Set) (encode : Word → Code) (k : ActivationKind) where
  open import LawV2.SelfContainmentGenerativity using (⊤; tt; c-ctx)

  Supports : Set
  Supports = Σ (Code → Triple → Bool) (λ D →
             ∀ w i → D (encode w) (save i) ≡ answer i (append-g w))

  ledger : Agenda
  ledger = record
    { Question = ⊤ ; kind = λ _ → k ; Old = λ _ → Supports
    ; Missing = λ _ → ¬ Supports ; exclusive = λ _ yes no → no yes }

  active : ∀ (p : Proposal ledger) → k ≡ c-ctx → ¬ Supports →
           LiveCL5Debt (Proposal.guard p)
  active p tagged missing = live-cl5 tt tagged missing

  requires : ∀ (p : Proposal ledger) → LiveCL5Debt (Proposal.guard p) →
             (k ≡ c-ctx) × (¬ Supports)
  requires p (live-cl5 _ tagged missing) = tagged , missing

module Boundary (k : ActivationKind) where
  open import LawV2.SelfContainmentGenerativity using (c-ctx)
  module Finished = Extension Literal compile k
  module OpenPrefix = Extension Summary summarize k

  lost : ¬ Finished.Supports
  lost (D , exact) = append-conflict
    (trans (sym (exact stop i)) (exact (prior stop) i))
    where
    i = sample (bits false false false)

  conditional : ∀ (p : Proposal Finished.ledger) → k ≡ c-ctx →
                LiveCL5Debt (Proposal.guard p)
  conditional p tagged = Finished.active p tagged lost

  enough : OpenPrefix.Supports
  enough = (λ f t → Triple.a (transform (resume f (add stop)) t)) ,
           (λ w i → summary-correct w (add stop) i)

  repaired : ∀ (p : Proposal OpenPrefix.ledger) →
             ¬ LiveCL5Debt (Proposal.guard p)
  repaired p (live-cl5 _ _ missing) = missing enough
