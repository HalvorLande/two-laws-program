{-# OPTIONS --safe --without-K #-}

-- Realize every decidable family of incidence rows with checked
-- substitutions. In particular, the abstract extremal examples in
-- CoverDepth are actual tests of public presentation in CoverTree.
module Wall1.CoverTreeRows where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import LawV2.GenericSubstitutionNaturality using
  (bound; free; k-app; k-unit-ty; k-var; subst; cong)
open import LawV2.SelfContainmentGenerativity using
  (_×_; _,_; _≤_; z≤n; s≤s; ⊥; ⊥-elim; ¬_; _⊎_; inl; inr; Fin; fzero; fsuc; fsuc-inj)
open import Wall1.ReflectFixed using (Public; extend; name; feed)
open import Wall1.CoverBody using (Uses; hit; left; right)
open import Wall1.CoverForward using (Presented)
import Wall1.CoverTree as U
import Wall1.CoverDepth as T
import Wall1.ReflectReduction as D
import Wall1.ReflectBackend as B
import Wall1.SpecializeDiamond as R
open R using (same)

Dec : Set → Set
Dec X = X ⊎ ¬ X

-- Lift an implication on positions to an implication on surviving paths.
paths : ∀ {S : Set} {r q : T.Row S} {t} →
  (∀ p → r p → q p) → T.Seen r t → T.Seen q t
paths h T.hit = T.hit
paths h (T.method a) = T.method (paths h a)
paths h (T.index a) = T.index (paths h a)
paths h (T.first {s} u a) = T.first (h (T.at s T.left) u) (paths h a)
paths h (T.second {s} u a) = T.second (h (T.at s T.right) u) (paths h a)

module Rows {S I : Set} (r : I → T.Row S) (yes : ∀ i p → Dec (r i p)) where
  open U.Unit S
  module Abstract = T.Panel r

  -- Each choice checks under x:U and y:U and has precisely the
  -- requested set of free parameters. No operation needs to inspect
  -- another selector. The two-input case uses independent op : U,U → U.
  record Choice (A B′ : Set) : Set where
    constructor pick
    field
      term : Template
      shape : Public (extend (extend ar)) 0 term
      check : D.Strict (B.add (B.add L k-unit-ty) k-unit-ty) term k-unit-ty
      l-in : A → Uses (free bound) term
      l-out : Uses (free bound) term → A
      r-in : B′ → Uses bound term
      r-out : Uses bound term → B′
  open Choice

  choose : ∀ {A B′} → Dec A → Dec B′ → Choice A B′
  choose (inl a) (inl b′) =
    pick (k-app (k-app (k-var (free (free op))) (k-var (free bound))) (k-var bound))
      (feed (feed (name _) (name _)) (name _))
      (D.app (D.app (D.wk (D.wk (ref op))) (D.wk (D.var same same)) same)
        (D.var same same) same)
      (λ _ → left (right hit)) (λ _ → a) (λ _ → right hit) (λ _ → b′)
  choose (inl a) (inr no) = pick (k-var (free bound)) (name _)
    (D.wk (D.var same same)) (λ _ → hit) (λ _ → a) (λ q → ⊥-elim (no q)) (λ ())
  choose (inr no) (inl b′) = pick (k-var bound) (name _)
    (D.var same same) (λ q → ⊥-elim (no q)) (λ ()) (λ _ → hit) (λ _ → b′)
  choose (inr no) (inr never) = pick (k-var (free (free v))) (name _)
    (D.wk (D.wk (ref v))) (λ q → ⊥-elim (no q)) (λ ()) (λ q → ⊥-elim (never q)) (λ ())

  entry : ∀ i s → Choice (r i (T.at s T.left)) (r i (T.at s T.right))
  entry i s = choose (yes i (T.at s T.left)) (yes i (T.at s T.right))

  test : I → Test
  test i s = term (entry i s)

  valid : ∀ i → Valid (test i)
  valid i s = shape (entry i s)

  assignment : ∀ i → D.Typed L L (install (test i))
  assignment i = typed {r = test i} (λ s → D.lam (D.owner same)
    (D.lam (D.owner same) (check (entry i s)) same) same)

  delivered : ∀ i t → D.Strict L (subst (install (test i)) (embed t)) k-unit-ty
  delivered i t = D.reindex {L = L} {M = L} {σ = install (test i)} (assignment i) (checked t)

  to : ∀ i p → r i p → support (test i) p
  to i (T.at s T.left) = l-in (entry i s)
  to i (T.at s T.right) = r-in (entry i s)

  from : ∀ i p → support (test i) p → r i p
  from i (T.at s T.left) = l-out (entry i s)
  from i (T.at s T.right) = r-out (entry i s)

  module Concrete = Panel test valid

  read : ∀ {d} → Concrete.Failure d → Abstract.Failure d
  read f with Concrete.read f
  ... | t , limit , seen , miss = t , limit , seen , λ i q → miss i (paths (to i) q)

  build : ∀ {d} → Abstract.Failure d → Concrete.Failure d
  build (t , limit , seen , miss) = Concrete.build
    (t , limit , seen , λ i q → miss i (paths (from i) q))

  exact : ∀ {d} → Abstract.Least Abstract.Failure d → Abstract.Least Concrete.Failure d
  exact (f , low) = build f , λ g → low (read g)

  detect : Abstract.Detects → ∀ t → ¬ Presented ar (embed t) →
    Σ I (λ i → ¬ Presented ar (subst (install (test i)) (embed t)))
  detect h t fail with h (open-seen {t} fail)
  ... | i , q = i , rejects {test i} {t} (valid i) (paths (to i) q)

  incomplete : ∀ i → ¬ (∀ p → r i p) → ¬ (∀ p → support (test i) p)
  incomplete i miss h = miss (λ p → from i p (h p))

-- Use the 2k rows each missing one of the 2k argument positions.
-- The minimum height of a checked false positive is exactly 2k.
module Sharp (k : Nat) where
  module A = T.Sharp k

  private
    distinct : ∀ {n} (i j : Fin n) → Dec (¬ (i ≡ j))
    distinct fzero fzero = inr (λ q → q refl)
    distinct fzero (fsuc _) = inl (λ ())
    distinct (fsuc _) fzero = inl (λ ())
    distinct (fsuc i) (fsuc j) with distinct i j
    ... | inl no = inl (λ e → no (fsuc-inj e))
    ... | inr eq = inr (λ no → eq (λ e → no (cong fsuc e)))

  module Tests = Rows A.omit (λ i p → distinct (T.number p) i)

  tight : Tests.Abstract.Least Tests.Concrete.Failure (T.twice k)
  tight = Tests.exact A.tight

-- On countably many selectors, keep both inputs below i and replace
-- all others by the single public constant v. Every finite tree with
-- an exposed hidden call is detected, yet no one test covers all names.
module Cutoffs where
  private
    le : ∀ m n → Dec (m ≤ n)
    le zero n = inl z≤n
    le (suc m) zero = inr (λ ())
    le (suc m) (suc n) with le m n
    ... | inl h = inl (s≤s h)
    ... | inr no = inr (λ { (s≤s h) → no h })

    yes : ∀ i p → Dec (T.Cutoffs.row i p)
    yes i (T.at j _) = le (suc j) i

  module Tests = Rows T.Cutoffs.row yes
  open U.Unit Nat

  detects : ∀ t → ¬ Presented ar (embed t) →
    Σ Nat (λ i → ¬ Presented ar (subst (install (Tests.test i)) (embed t)))
  detects = Tests.detect T.Cutoffs.detects

  incomplete : ∀ i → ¬ (∀ p → support (Tests.test i) p)
  incomplete i = Tests.incomplete i (T.Cutoffs.incomplete i)
