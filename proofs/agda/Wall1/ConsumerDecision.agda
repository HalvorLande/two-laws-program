{-# OPTIONS --safe --without-K #-}

-- Decide exact output reachability on any specified normal target.
-- No normalization of untyped input is attempted.
module Wall1.ConsumerDecision where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (zero; suc)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import LawV2.GenericSubstitutionNaturality
open import Wall1.ConsumerSyntax
open import Wall1.ConsumerReplay using (Normal; Join; same-target)

private variable V : Set

data Decision (A : Set) : Set where
  yes : A → Decision A
  no : (A → Empty) → Decision A

data Short {V : Set} : KTm V → Set where
  partial : ∀ {p m} → Short (section p m)

-- The only exception to the ordinary application check is the third
-- argument of E. Inspecting the function spine takes constant depth.
spine : (f : KTm V) → Decision (Short f)
spine (k-app (k-app (k-global zero) p) m) = yes partial
spine (k-app (k-app (k-global (suc _)) p) m) = no λ ()
spine (k-app (k-app (k-sort _) _) _) = no λ ()
spine (k-app (k-sort _) _) = no λ ()
spine (k-sort _) = no λ ()
spine (k-app (k-app (k-var _) _) _) = no λ ()
spine (k-app (k-var _) _) = no λ ()
spine (k-var _) = no λ ()
spine (k-app (k-global _) _) = no λ ()
spine (k-global _) = no λ ()
spine (k-app (k-app (k-pi _ _) _) _) = no λ ()
spine (k-app (k-pi _ _) _) = no λ ()
spine (k-pi _ _) = no λ ()
spine (k-app (k-app (k-sigma _ _) _) _) = no λ ()
spine (k-app (k-sigma _ _) _) = no λ ()
spine (k-sigma _ _) = no λ ()
spine (k-app (k-app (k-lam _ _) _) _) = no λ ()
spine (k-app (k-lam _ _) _) = no λ ()
spine (k-lam _ _) = no λ ()
spine (k-app (k-app (k-app _ _) _) _) = no λ ()
spine (k-app (k-app (k-pair _ _ _) _) _) = no λ ()
spine (k-app (k-pair _ _ _) _) = no λ ()
spine (k-pair _ _ _) = no λ ()
spine (k-app (k-app (k-fst _) _) _) = no λ ()
spine (k-app (k-fst _) _) = no λ ()
spine (k-fst _) = no λ ()
spine (k-app (k-app (k-snd _) _) _) = no λ ()
spine (k-app (k-snd _) _) = no λ ()
spine (k-snd _) = no λ ()
spine (k-app (k-app k-unit-ty _) _) = no λ ()
spine (k-app k-unit-ty _) = no λ ()
spine k-unit-ty = no λ ()
spine (k-app (k-app k-unit _) _) = no λ ()
spine (k-app k-unit _) = no λ ()
spine k-unit = no λ ()

permit : (q : Mode) (p : KTm V) → Decision (Permit q p)
permit direct p = yes (any refl)
permit wrapped (k-lam _ _) = yes body
permit wrapped (k-sort _) = no λ { (any ()) }
permit wrapped (k-var _) = no λ { (any ()) }
permit wrapped (k-global _) = no λ { (any ()) }
permit wrapped (k-pi _ _) = no λ { (any ()) }
permit wrapped (k-sigma _ _) = no λ { (any ()) }
permit wrapped (k-app _ _) = no λ { (any ()) }
permit wrapped (k-pair _ _ _) = no λ { (any ()) }
permit wrapped (k-fst _) = no λ { (any ()) }
permit wrapped (k-snd _) = no λ { (any ()) }
permit wrapped k-unit-ty = no λ { (any ()) }
permit wrapped k-unit = no λ { (any ()) }

module Check (q : Mode) where
  open Access q

  apply-test : {f x : KTm V} → (Short f → Empty) → Decision (OK f) →
    Decision (OK x) → Decision (OK (k-app f x))
  apply-test h (yes a) (yes b) = yes (app a b)
  apply-test h (no n) _ = no λ { (app a _) → n a ; (call _ _ _ _) → h partial }
  apply-test h _ (no n) = no λ { (app _ b) → n b ; (call _ _ _ b) → n b }

  use-test : {p m x : KTm V} → Decision (Permit q p) → Decision (OK p) →
    Decision (OK m) → Decision (OK x) → Decision (OK (use p m x))
  use-test (yes h) (yes a) (yes b) (yes c) = yes (call h a b c)
  use-test (no n) _ _ _ = no λ { (app a _) → no-section a ; (call h _ _ _) → n h }
  use-test _ (no n) _ _ = no λ { (app a _) → no-section a ; (call _ a _ _) → n a }
  use-test _ _ (no n) _ = no λ { (app a _) → no-section a ; (call _ _ b _) → n b }
  use-test _ _ _ (no n) = no λ { (app a _) → no-section a ; (call _ _ _ c) → n c }

  check : (t : KTm V) → Decision (OK t)
  check (k-sort _) = yes sort
  check (k-var _) = yes var
  check (k-global zero) = no λ ()
  check (k-global (suc _)) = yes old
  check k-unit-ty = yes unitTy
  check k-unit = yes point
  check (k-pi a b) with check a | check b
  ... | yes a | yes b = yes (pi a b)
  ... | no n | _ = no λ { (pi a _) → n a }
  ... | _ | no n = no λ { (pi _ b) → n b }
  check (k-lam a b) with check a | check b
  ... | yes a | yes b = yes (lam a b)
  ... | no n | _ = no λ { (lam a _) → n a }
  ... | _ | no n = no λ { (lam _ b) → n b }
  check (k-sigma a b) with check a | check b
  ... | yes a | yes b = yes (sum a b)
  ... | no n | _ = no λ { (sum a _) → n a }
  ... | _ | no n = no λ { (sum _ b) → n b }
  check (k-pair a b c) with check a | check b | check c
  ... | yes a | yes b | yes c = yes (pair a b c)
  ... | no n | _ | _ = no λ { (pair a _ _) → n a }
  ... | _ | no n | _ = no λ { (pair _ b _) → n b }
  ... | _ | _ | no n = no λ { (pair _ _ c) → n c }
  check (k-fst a) with check a
  ... | yes a = yes (first a)
  ... | no n = no λ { (first a) → n a }
  check (k-snd a) with check a
  ... | yes a = yes (second a)
  ... | no n = no λ { (second a) → n a }
  check (k-app f x) with spine f
  ... | no h = apply-test h (check f) (check x)
  ... | yes (partial {p} {m}) = use-test (permit q p) (check p) (check m) (check x)

  Matches : Theory → KTm V → Set
  Matches {V} i t = Σ (KTm V) (λ a → Σ (OK a) (λ _ → Join i a t))

  decide : {i : Theory} (t : KTm V) → Normal i t → Decision (Matches i t)
  decide t nf with check t
  ... | yes h = yes (t , h , t , done , done)
  ... | no bad = no λ { (a , h , j) → bad (necessary (same-target h nf j)) }

  -- A lambda can turn a forbidden term into a legal one by supplying
  -- exactly the missing final argument. There are no other exceptions.
  data CanExpand {V : Set} : KTm V → Set where
    already : ∀ {f} → OK f → CanExpand f
    last : ∀ {p m} → Permit q p → OK p → OK m → CanExpand (section p m)

  forward : {f : KTm V} → CanExpand f → OK (expand f)
  forward (already h) = lam unitTy (app (rename-ok free h) var)
  forward (last h a b) = capture h a b

  backward : {f : KTm V} → OK (expand f) → CanExpand f
  backward {f = f} h with closed (app h point) (applied {i = stock} f k-unit)
  ... | app a _ = already a
  ... | call h a b _ = last h a b

  -- The whole wrapped call also checks the two other inputs.
  unpack-call : {p m x : KTm V} → OK (use (expand p) m x) →
    Σ (CanExpand p) (λ _ → Σ (OK m) (λ _ → OK x))
  unpack-call (app (app (app () _) _) _)
  unpack-call (call h a b c) = backward a , b , c

  pack-call : {p m x : KTm V} → CanExpand p → OK m → OK x →
    OK (use (expand p) m x)
  pack-call a b c = call body (forward a) b c
