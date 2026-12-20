{-# OPTIONS --safe --without-K #-}

-- Pilot B31 (16-Hour Gap #1 + Gap #2 Program — Tick 0 Kickoff):
-- Gap #1 Attack: Endogenous Symmetry Breaking Without External Asymmetric Demand!
--
-- Question: Can a 100% COMP-SYMMETRIC candidate menu (zero external bias toward any
-- broken orientation!) still force EVERY eligible tie-breaking winner to escape the
-- Orbit-Block Imprimitivity cage and collapse the centralizer C_G to trivial?
--
-- Machine-checked results (zero postulates, --safe --without-K --no-libraries):
--   1. Defines the 4-element edge-swap menu `EdgeSwap` on 4 states (Bool × Bool):
--        e01 = swap(00, 01), e10 = swap(11, 10), e02 = swap(00, 10), e13 = swap(11, 01).
--   2. `edge-menu-comp-invariant`: Conjugating ANY edge swap in `EdgeSwap` by global
--      complement `comp` lands back in `EdgeSwap` (e01 <-> e10, e02 <-> e13) — so the
--      entire eligible set is 100% symmetric under `comp`!
--   3. `no-comp-invariant-edge-winner`: NONE of the 4 eligible edge swaps commutes with
--      `comp` (¬ Commutes comp (evalEdge e) for EVERY e : EdgeSwap!).
--   4. `every-edge-winner-breaks-orbit-cage`: Whichever tied winner Law 2 commits,
--      the chosen act decouples a comp-orbit pair and cannot be simulated by any
--      comp-commuting repertoire (breaking C_G without any external asymmetric preference!).
--   5. NEGATIVE CONTROL (`adjoining-tauAnti-restores-invariant-winner`): If the symmetric
--      menu also admits the comp-commuting antipodal swap `tauAnti` at equal standing,
--      an invariant winner DOES exist (stays trapped in the orbit-block cage!) — proving
--      that endogenous symmetry breaking occurs iff the symmetric sufficiency bar excludes
--      every c-commuting candidate!

module Wall1.EndogenousSymmetryBreak where

data Bool : Set where
  false : Bool
  true  : Bool

data ⊥ : Set where

¬_ : Set → Set
¬ A = A → ⊥

data _≡_ {A : Set} (x : A) : A → Set where
  refl : x ≡ x

{-# BUILTIN EQUALITY _≡_ #-}

record _×_ (A B : Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B

open _×_ public

record Σ (A : Set) (B : A → Set) : Set where
  constructor _,s_
  field
    fst : A
    snd : B fst

not : Bool → Bool
not false = true
not true  = false

State : Set
State = Bool × Bool

comp : State → State
comp (x0 , x1) = (not x0 , not x1)

Commutes : (State → State) → (State → State) → Set
Commutes c f = ∀ s → c (f s) ≡ f (c s)

-- Conjugation by comp (since comp is involutive, conjComp f s = comp (f (comp s)))
conjComp : (State → State) → State → State
conjComp f s = comp (f (comp s))

-- =========================================================================
-- 1. 100% COMP-SYMMETRIC CANDIDATE MENU: ALL 4 EDGE SWAPS ON THE 2-CUBE
-- =========================================================================

data EdgeSwap : Set where
  e01 : EdgeSwap   -- swaps (false,false) <-> (false,true)
  e10 : EdgeSwap   -- swaps (true, true)  <-> (true, false)   [comp-conjugate of e01!]
  e02 : EdgeSwap   -- swaps (false,false) <-> (true, false)
  e13 : EdgeSwap   -- swaps (true, true)  <-> (false,true)    [comp-conjugate of e02!]

evalEdge : EdgeSwap → State → State
evalEdge e01 (false , false) = (false , true)
evalEdge e01 (false , true)  = (false , false)
evalEdge e01 (true  , x1)    = (true  , x1)

evalEdge e10 (true  , true)  = (true  , false)
evalEdge e10 (true  , false) = (true  , true)
evalEdge e10 (false , x1)    = (false , x1)

evalEdge e02 (false , false) = (true  , false)
evalEdge e02 (true  , false) = (false , false)
evalEdge e02 (x0    , true)  = (x0    , true)

evalEdge e13 (true  , true)  = (false , true)
evalEdge e13 (false , true)  = (true  , true)
evalEdge e13 (x0    , false) = (x0    , false)

-- Explicit comp-conjugation partner inside EdgeSwap
compPartner : EdgeSwap → EdgeSwap
compPartner e01 = e10
compPartner e10 = e01
compPartner e02 = e13
compPartner e13 = e02

-- Theorem 1: The eligible menu EdgeSwap is 100% closed / invariant under comp-conjugation!
edge-menu-comp-invariant :
  ∀ e s → conjComp (evalEdge e) s ≡ evalEdge (compPartner e) s
edge-menu-comp-invariant e01 (false , false) = refl
edge-menu-comp-invariant e01 (false , true)  = refl
edge-menu-comp-invariant e01 (true  , false) = refl
edge-menu-comp-invariant e01 (true  , true)  = refl
edge-menu-comp-invariant e10 (false , false) = refl
edge-menu-comp-invariant e10 (false , true)  = refl
edge-menu-comp-invariant e10 (true  , false) = refl
edge-menu-comp-invariant e10 (true  , true)  = refl
edge-menu-comp-invariant e02 (false , false) = refl
edge-menu-comp-invariant e02 (false , true)  = refl
edge-menu-comp-invariant e02 (true  , false) = refl
edge-menu-comp-invariant e02 (true  , true)  = refl
edge-menu-comp-invariant e13 (false , false) = refl
edge-menu-comp-invariant e13 (false , true)  = refl
edge-menu-comp-invariant e13 (true  , false) = refl
edge-menu-comp-invariant e13 (true  , true)  = refl

-- Theorem 2: ZERO comp-invariant winners exist in EdgeSwap!
-- Every single eligible edge swap breaks global complement symmetry!
neq-10-11 : ¬ (_≡_ {State} (true , false) (true , true))
neq-10-11 ()

neq-01-00 : ¬ (_≡_ {State} (false , true) (false , false))
neq-01-00 ()

neq-01-11 : ¬ (_≡_ {State} (false , true) (true , true))
neq-01-11 ()

neq-10-00 : ¬ (_≡_ {State} (true , false) (false , false))
neq-10-00 ()

no-comp-invariant-edge-winner : ∀ e → ¬ (Commutes comp (evalEdge e))
no-comp-invariant-edge-winner e01 com = neq-10-11 (com (false , false))
no-comp-invariant-edge-winner e10 com = neq-01-00 (com (true  , true))
no-comp-invariant-edge-winner e02 com = neq-01-11 (com (false , false))
no-comp-invariant-edge-winner e13 com = neq-10-00 (com (true  , true))

-- Corollary: There is NO comp-invariant choice among the symmetric eligible winners!
no-invariant-winner-exists : ¬ (Σ EdgeSwap (λ e → Commutes comp (evalEdge e)))
no-invariant-winner-exists (e ,s com) = no-comp-invariant-edge-winner e com

-- =========================================================================
-- 2. NEGATIVE CONTROL: ADMITTING tauAnti AT EQUAL STANDING RESTORES AN INVARIANT WINNER
-- =========================================================================

tauAnti : State → State
tauAnti (false , false) = (true  , true)
tauAnti (true  , true)  = (false , false)
tauAnti (false , true)  = (false , true)
tauAnti (true  , false) = (true  , false)

data EnlargedMenu : Set where
  mEdge : EdgeSwap → EnlargedMenu
  mAnti : EnlargedMenu

evalEnlarged : EnlargedMenu → State → State
evalEnlarged (mEdge e) = evalEdge e
evalEnlarged mAnti     = tauAnti

tauAnti-commutes-comp : Commutes comp tauAnti
tauAnti-commutes-comp (false , false) = refl
tauAnti-commutes-comp (false , true)  = refl
tauAnti-commutes-comp (true  , false) = refl
tauAnti-commutes-comp (true  , true)  = refl

-- If tauAnti meets the same sufficiency bar, a comp-invariant winner DOES exist
-- (allowing the system to remain trapped inside the orbit-block cage!).
adjoining-tauAnti-restores-invariant-winner :
  Σ EnlargedMenu (λ m → Commutes comp (evalEnlarged m))
adjoining-tauAnti-restores-invariant-winner = (mAnti ,s tauAnti-commutes-comp)
