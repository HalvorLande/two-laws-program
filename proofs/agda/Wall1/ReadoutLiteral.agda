{-# OPTIONS --safe --without-K #-}

module Wall1.ReadoutLiteral where

open import Wall1.ReturnSyntax
open import Wall1.ReadoutTrace
open import Wall1.ReadoutSound
open import Wall1.TransportAnchor using (pi; lam; app; sigma; pair; fst; snd)
open import Wall1.ReturnBoundary using (P) renaming (family to family-decl)
open import Agda.Builtin.Nat using (_+_)
open import LawV2.SelfContainmentGenerativity using (_<_; z≤n; s≤s)

-- A fixed prefix and any finite list of further payload inputs.
A v w : Expr
A = P point
v = meta 1 []
w = meta 2 []
Γ = empty ▻ family-decl ▻ decl [] A ▻ decl [] A

inputs : Nat → Tel
inputs zero = nil
inputs (suc n) = inputs n ▹ A

private
  pred-slot : List Tree → Tree
  pred-slot (t ∷ []) = family t
  pred-slot _ = bad

  fixed : Expr → List Tree → Tree
  fixed x [] = source x
  fixed x _ = bad

  pred-stable : ∀ {as bs} → Same as bs → kind (pred-slot as) ≡ kind (pred-slot bs)
  pred-stable none = refl
  pred-stable (more _ none) = refl
  pred-stable (more _ (more _ _)) = refl

  fixed-stable : ∀ x {as bs} → Same as bs → kind (fixed x as) ≡ kind (fixed x bs)
  fixed-stable x none = refl
  fixed-stable x (more _ _) = refl

world : World
world zero = op pred-slot pred-stable
world 1 = op (fixed v) (fixed-stable v)
world 2 = op (fixed w) (fixed-stable w)
world (suc (suc (suc _))) = op (λ _ → bad) (λ _ → refl)

real : Real Γ world
real last stop = leaf w
real (old last) stop = leaf v
real (old (old last)) (next a stop) = code (pred (clean a))
real (old (old (old ())))

-- Out-of-scope names are invalid. Retain the original local number
-- even as we look farther to the left in the input list.
mark : Nat → Nat → Nat → Tree
mark zero i k = bad
mark (suc n) zero k = source (local k)
mark (suc n) (suc i) k = mark n i k

names : Nat → Env
names n i = mark n i i

live : ∀ n (f : Nat → Nat) → Live world (inputs n) (λ i → mark n i (f i))
live zero f = tt
live (suc n) f = live n (λ i → f (suc i)) , leaf _

data Input (n : Nat) : Expr → Set where
  left : Input n v
  right : Input n w
  formal : ∀ {i} → i < n → Input n (local i)

tr : Nat → Expr → Tree
tr n e = val world (names n) e

checked : ∀ {n p e B} → Der p Γ (inputs n) e B → Good (kind (tr n B)) (tr n e)
checked {n} {p} d = Check.sound p d world (names n) real (live n (λ i → i))

-- This observer follows the method branch. It is defined on *all*
-- raw expressions, including intermediate endpoints in a conversion.
pick : Expr → Expr
pick (local i) = local i
pick (meta i _) = meta i []
pick (elim _ b _) = pick b
pick _ = point

follow : ∀ {a b} → pick a ≡ pick b → ∀ D → pick (inst D a) ≡ pick (inst D b)
follow e (local zero) = e
follow e (local (suc i)) = refl
follow e (meta _ _) = refl
follow {a} {b} e (elim _ m _) = follow {a} {b} e m
follow e (sort _) = refl
follow e (unit-type) = refl
follow e (point) = refl
follow e (pi _ _) = refl
follow e (lam _ _) = refl
follow e (app _ _) = refl
follow e (sigma _ _) = refl
follow e (pair _ _ _) = refl
follow e (fst _) = refl
follow e (snd _) = refl

preserved : ∀ {a b} → a ≈ b → pick a ≡ pick b
preserved same = refl
preserved (back e) = sym (preserved e)
preserved (chain e f) = trans (preserved e) (preserved f)
preserved compute = refl
preserved (motive-step _) = refl
preserved (argument _) = refl
preserved (through D {a} {b} e) = follow {a} {b} (preserved e) D

private
  bad-input : ∀ {n i k} → Good index (mark n i k) → ⊥
  bad-input {zero} ()
  bad-input {suc n} {zero} ()
  bad-input {suc n} {suc i} {k} h = bad-input {n} {i} {k} h

  payload : ∀ {n i k} → Good fibre (mark n i k) → i < n
  payload {zero} ()
  payload {suc n} {zero} h = s≤s z≤n
  payload {suc n} {suc i} {k} h = s≤s (payload {n} {i} {k} h)

-- Each step uses argument congruence and the registered computation.
-- The motive itself need never be rewritten to expose this result.
ground : ∀ {n} e → Good index (tr n e) → e ≈ point
ground point h = same
ground {n} (local i) h = ⊥-elim (bad-input {n} {i} {i} h)
ground (meta 0 []) ()
ground (meta 0 (_ ∷ [])) ()
ground (meta 0 (_ ∷ _ ∷ _)) ()
ground (meta 1 []) ()
ground (meta 1 (_ ∷ _)) ()
ground (meta 2 []) ()
ground (meta 2 (_ ∷ _)) ()
ground (meta (suc (suc (suc _))) _) ()
ground {n} (elim A b t) (use-at _ m u) =
  chain (argument (ground {n} t u)) (chain compute (ground {n} b m))
ground (sort _) ()
ground (unit-type) ()
ground (pi _ _) ()
ground (lam _ _) ()
ground (app _ _) ()
ground (sigma _ _) ()
ground (pair _ _ _) ()
ground (fst _) ()
ground (snd _) ()

origin : ∀ {n} e → Good fibre (tr n e) → Input n (pick e) × (e ≈ pick e)
origin {n} (local i) h = formal (payload {n} {i} {i} h) , same
origin (meta 0 []) ()
origin (meta 0 (_ ∷ [])) ()
origin (meta 0 (_ ∷ _ ∷ _)) ()
origin (meta 1 []) _ = left , same
origin (meta 1 (_ ∷ _)) ()
origin (meta 2 []) _ = right , same
origin (meta 2 (_ ∷ _)) ()
origin (meta (suc (suc (suc _))) _) ()
origin {n} (elim A b t) (use-at _ m u) with origin {n} b m
... | found , step = found , chain (argument (ground {n} t u)) (chain compute step)
origin (sort _) ()
origin (unit-type) ()
origin (point) ()
origin (pi _ _) ()
origin (lam _ _) ()
origin (app _ _) ()
origin (sigma _ _) ()
origin (pair _ _ _) ()
origin (fst _) ()
origin (snd _) ()

at-point : ∀ {p n e} → Der p Γ (inputs n) e unit-type → e ≈ point
at-point {n = n} {e} d = ground {n} e (checked d)

selects : ∀ {p n e u} → Der p Γ (inputs n) e (P u) → Input n (pick e) × (e ≈ pick e)
selects {n = n} {e} d = origin {n} e (checked d)

complete : ∀ {p n e f} → Der p Γ (inputs n) e A → Der p Γ (inputs n) f A →
           pick e ≡ pick f → e ≈ f
complete {n = n} {e} {f} h k eq with selects h | selects k
... | _ , a | _ , b = chain a (subst (λ t → t ≈ f) (sym eq) (back b))
