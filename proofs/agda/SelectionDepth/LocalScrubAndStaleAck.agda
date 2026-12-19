{-# OPTIONS --safe --without-K #-}

module SelectionDepth.LocalScrubAndStaleAck where

------------------------------------------------------------------------
-- Wave 3 Target C (Task B21): Local Write-Back Scrubbing Under Peer Cut,
-- Parity Detection vs. Independent-Record Correction, and Stale-Ack
-- Supersession Under Delayed Reconciliation.
--
-- Machine-checks (zero postulates, --safe --without-K):
--  1. Exact 6-cell encoding (p, b, c, p^b, p^c, b^c) + majority decoder:
--     - Without local write-back (peer cut): flip-p before Visit 1 and
--       flip-pb before Visit 2 corrupts decoded p (false -> true)!
--     - With local write-back scrub (peer cut): Visit 1 restores clean
--       encoding, so flip-pb before Visit 2 still decodes (false, true, false)!
--     - Bound vs. Unbound on IDENTICAL receipt (a=0, y=1): bound issues
--       corrective write, unbound leaves setting untouched!
--  2. 4-cell even-parity detection vs. correction obstruction:
--     - Flipping p in encode4(0,1,0) produces the EXACT SAME 4-bit word
--       (1101) as flipping parity in encode4(1,1,0)!
--     - Parity detects the odd-weight fault (100%), yet CANNOT locate it
--       without an independent peer record!
--  3. Delayed reconciliation & stale acknowledgement supersession:
--     - Epoch-blind handler accepts stale Ack(0) after Obl(1) supersedes
--       Obl(0), violating the active epoch-1 commitment!
--     - Epoch-guarded handler rejects stale Ack(0) (0 != 1) and preserves
--       Obl(1, true, true)!
------------------------------------------------------------------------

data _≡_ {A : Set} (x : A) : A → Set where
  refl : x ≡ x

infix 4 _≡_

data ⊥ : Set where

¬_ : Set → Set
¬ A = A → ⊥

data Bool : Set where
  false true : Bool

not : Bool → Bool
not false = true
not true  = false

_xor_ : Bool → Bool → Bool
false xor b = b
true  xor b = not b

_and_ : Bool → Bool → Bool
false and _ = false
true  and b = b

_or_ : Bool → Bool → Bool
true  or _ = true
false or b = b

eqBool : Bool → Bool → Bool
eqBool false false = true
eqBool true  true  = true
eqBool _     _     = false

maj3 : Bool → Bool → Bool → Bool
maj3 a b c = (a and b) or ((a and c) or (b and c))

data ℕ : Set where
  zero : ℕ
  suc  : ℕ → ℕ

{-# BUILTIN NATURAL ℕ #-}

eqℕ : ℕ → ℕ → Bool
eqℕ zero    zero    = true
eqℕ (suc m) (suc n) = eqℕ m n
eqℕ _       _       = false

------------------------------------------------------------------------
-- PART 1: 6-Cell Protected Store — Peer-Cut Write-Back vs. Stale Voter
------------------------------------------------------------------------

record Logical : Set where
  constructor log3
  field
    pol   : Bool
    bound : Bool
    targ  : Bool

record Store6 : Set where
  constructor st6
  field
    c0 c1 c2 c3 c4 c5 : Bool   -- (p, b, c, p^b, p^c, b^c)

encode6 : Logical → Store6
encode6 (log3 p b c) = st6 p b c (p xor b) (p xor c) (b xor c)

decode6 : Store6 → Logical
decode6 (st6 p b c pb pc bc) =
  log3 (maj3 p (b xor pb) (c xor pc))
       (maj3 b (p xor pb) (c xor bc))
       (maj3 c (p xor pc) (b xor bc))

scrub6 : Store6 → Store6
scrub6 s = encode6 (decode6 s)

flip-p : Store6 → Store6
flip-p (st6 p b c pb pc bc) = st6 (not p) b c pb pc bc

flip-pb : Store6 → Store6
flip-pb (st6 p b c pb pc bc) = st6 p b c (not pb) pc bc

-- Policy: given decoded Logical and receipt (a, y):
--   external disturbance e = a xor p xor y
--   shouldWrite            = bound and (not (eqBool y targ))
--   correctiveAction       = p xor targ  (when shouldWrite = true)
shouldWrite : Logical → Bool → Bool
shouldWrite (log3 _ b c) y = b and not (eqBool y c)

initBound0 : Logical
initBound0 = log3 false true false

initUnbound0 : Logical
initUnbound0 = log3 false false false

-- Theorem 1a: WITHOUT write-back scrubbing (peer cut), flip-p then flip-pb
--             corrupts decoded polarity from false to true!
false≢true : ¬ (false ≡ true)
false≢true ()

nonscrubbed-fails-two-faults :
  Logical.pol (decode6 (flip-pb (flip-p (encode6 initBound0)))) ≡ true
nonscrubbed-fails-two-faults = refl

nonscrubbed-corrupts-polarity :
  ¬ (Logical.pol (decode6 (flip-pb (flip-p (encode6 initBound0)))) ≡ Logical.pol initBound0)
nonscrubbed-corrupts-polarity ()

-- Theorem 1b: WITH local write-back scrub (peer cut!), Visit 1 cleans flip-p
--             so Visit 2's flip-pb still decodes to the EXACT original Logical!
local-scrub-survives-peer-cut :
  decode6 (flip-pb (scrub6 (flip-p (encode6 initBound0)))) ≡ initBound0
local-scrub-survives-peer-cut = refl

-- Theorem 1c: On the IDENTICAL receipt y = true (with a = false, p = false),
--             bound owes 0 -> issues corrective write (true),
--             unbound      -> leaves setting alone (false)!
bound-vs-unbound-same-receipt :
  ¬ (shouldWrite initBound0 true ≡ shouldWrite initUnbound0 true)
bound-vs-unbound-same-receipt ()

------------------------------------------------------------------------
-- PART 2: 4-Cell Even-Parity Detection vs. Correction Obstruction
------------------------------------------------------------------------

record Store4 : Set where
  constructor st4
  field
    p4 b4 c4 par4 : Bool

encode4 : Logical → Store4
encode4 (log3 p b c) = st4 p b c ((p xor b) xor c)

paritySyndrome : Store4 → Bool
paritySyndrome (st4 p b c par) = ((p xor b) xor c) xor par

flip4-p : Store4 → Store4
flip4-p (st4 p b c par) = st4 (not p) b c par

flip4-par : Store4 → Store4
flip4-par (st4 p b c par) = st4 p b c (not par)

-- Two distinct bound states with opposite polarities: (0,1,0) vs (1,1,0)
stateA : Logical
stateA = log3 false true false

stateB : Logical
stateB = log3 true true false

-- Theorem 2a: Even parity DETECTS both single-bit faults (syndrome = true)!
parity-detects-faultA : paritySyndrome (flip4-p (encode4 stateA)) ≡ true
parity-detects-faultA = refl

parity-detects-faultB : paritySyndrome (flip4-par (encode4 stateB)) ≡ true
parity-detects-faultB = refl

-- Theorem 2b: EXACT COLLISION! Flipping p in stateA gives the IDENTICAL
--             4-bit word (1,1,0,1) as flipping parity in stateB!
--             No local decoder can recover the pre-fault logical state!
parity-collision-obstructs-local-correction :
  flip4-p (encode4 stateA) ≡ flip4-par (encode4 stateB)
parity-collision-obstructs-local-correction = refl

states-distinct : ¬ (stateA ≡ stateB)
states-distinct ()

------------------------------------------------------------------------
-- PART 3: Delayed Reconciliation & Stale Acknowledgement Supersession
------------------------------------------------------------------------

record Obligation : Set where
  constructor obl
  field
    epoch  : ℕ
    active : Bool
    target : Bool

record AckMsg : Set where
  constructor ack
  field
    ackEpoch : ℕ

-- Epoch-blind handler: any incoming Ack clears the active obligation!
applyAckBlind : Obligation → AckMsg → Obligation
applyAckBlind (obl e _ t) _ = obl e false t

-- Epoch-guarded handler: clears active ONLY when ackEpoch == current epoch!
applyAckGuarded : Obligation → AckMsg → Obligation
applyAckGuarded (obl e act t) (ack ae) with eqℕ ae e
... | true  = obl e false t
... | false = obl e act t

-- Obligation at epoch 1 (superseding epoch 0): owe true
supersededObl : Obligation
supersededObl = obl 1 true true

-- Stale acknowledgement from old epoch 0 arriving after supersession
staleAck0 : AckMsg
staleAck0 = ack 0

-- Theorem 3a: Epoch-blind handler falsely discharges the newer epoch-1 obligation!
blind-handler-corrupted-by-stale-ack :
  Obligation.active (applyAckBlind supersededObl staleAck0) ≡ false
blind-handler-corrupted-by-stale-ack = refl

-- Theorem 3b: Epoch-guarded handler rejects stale Ack(0) and preserves epoch-1!
guarded-handler-preserves-superseded-obl :
  applyAckGuarded supersededObl staleAck0 ≡ supersededObl
guarded-handler-preserves-superseded-obl = refl

-- Theorem 3c: Fresh Ack(1) properly discharges epoch-1 obligation!
guarded-handler-accepts-fresh-ack :
  Obligation.active (applyAckGuarded supersededObl (ack 1)) ≡ false
guarded-handler-accepts-fresh-ack = refl
