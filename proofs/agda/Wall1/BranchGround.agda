{-# OPTIONS --safe --without-K #-}

-- Store arbitrary tuples of earlier Unit expressions and earlier
-- evidence expressions. Give a fixed reader both tuples, the old
-- variables and a fresh late Unit argument. Test after setting all old
-- Unit variables to the point and all old evidence variables to one
-- method. The late argument and the dependent family stay opaque.
module Wall1.BranchGround where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Unit using (⊤; tt)
open import LawV2.SelfContainmentGenerativity using
  (_⊎_; inl; inr; ¬_; fzero; fsuc; cong)
open import Wall1.BranchMotive using (Out)
open import Wall1.BranchMarked using (Marked; show; unique; cast-out)
import Wall1.BranchOpaque as O
import Wall1.BranchRecord as R
import Wall1.PointSyntax as P
import Wall1.SuffixSyntax as D

private variable
  I A B C : Set

-- Substitution under a motive binder preserves the fresh bound name.
private
  weaken : (σ : A → P.Tm B) (t : P.Tm A) →
           P.plug (D.lift σ) (D.wk t) ≡ D.wk (P.plug σ t)
  weaken σ (P.v x) = refl
  weaken σ P.pt = refl
  weaken σ (P.rec a t) rewrite weaken σ a | weaken σ t = refl

  unit-law : {σ : A → P.Tm B} {τ : B → P.Tm C} {ρ : A → P.Tm C} →
             (∀ i → P.plug τ (σ i) P.≈ ρ i) → ∀ t →
             P.plug τ (P.plug σ t) P.≈ P.plug ρ t
  unit-law {σ = σ} {τ} ok t rewrite P.compose σ τ t = P.respect ok t

  motive-law : {σ : A → P.Tm B} {τ : B → P.Tm ⊤} {ρ : A → P.Tm ⊤} →
               (∀ i → P.plug τ (σ i) P.≈ ρ i) → ∀ t →
               P.plug (D.lift τ) (P.plug (D.lift σ) t) P.≈ P.plug (D.lift ρ) t
  motive-law {σ = σ} {τ} {ρ} ok = unit-law {σ = D.lift σ} {τ = D.lift τ} {ρ = D.lift ρ} up
    where
    up : ∀ i → P.plug (D.lift τ) (D.lift σ i) P.≈ D.lift ρ i
    up D.here = P.same
    up (D.old i) rewrite weaken τ (σ i) = P.along (λ x → P.v (D.old x)) (ok i)

-- X and Y index the old Unit and evidence inputs. F and G index the
-- stored Unit and evidence fields. No finiteness bound is imposed.
module Earlier (X Y F G : Set) where
  module U = R.Ground X F
  open U using (pin)
  Reader = D.Expr (D.More (X ⊎ F)) (Y ⊎ G)

  record Fields : Set where
    field
      units : F → P.Tm X
      evidence : G → D.Expr X Y
  open Fields

  owner : Fields → D.More (X ⊎ F) → D.Motive X
  owner r = D.lift (U.fill (units r))

  payload : Fields → Y ⊎ G → D.Expr (D.More X) Y
  payload r (inl y) = D.arg y
  payload r (inr g) = D.sub (λ x → P.v (D.old x)) D.arg (evidence r g)

  read : Reader → Fields → D.Expr (D.More X) Y
  read e r = D.sub (owner r) (payload r) e

  test : ∀ {V W} → D.Expr (D.More V) W → Out
  test = D.sub pin (λ _ → D.arg tt)

  -- This specialization respects the typing of a reader whose evidence
  -- inputs have arbitrary old indices. Each such index becomes the point.
  typed : ∀ (δ : Y → P.Tm X) {e t} →
          D.Check (λ y → D.wk (δ y)) e t →
          D.Check (λ _ → P.pt) (test e) (P.plug pin t)
  typed δ = D.Sub.typing pin (λ _ → D.arg tt)
    (λ y → D.conv (D.input tt) (P.flip (U.erase (δ y))))

  private
    owner-agrees : ∀ r i → P.plug pin (owner r i) P.≈ pin i
    owner-agrees r D.here = P.same
    owner-agrees r (D.old i) = U.erase (U.fill (units r) i)

    old-evidence : (e : D.Expr X Y) →
      test (D.sub (λ x → P.v (D.old x)) D.arg e) D.≃ D.arg tt
    old-evidence (D.arg _) = D.rid
    old-evidence (D.call A b t) =
      D.via (D.inside P.same (old-evidence b) (U.erase t)) D.compute

  -- Raw induction also excludes any well-typed sublanguage with these
  -- same operations. No completeness of an external checker is assumed.
  collapse : (e : Reader) (r : Fields) → test (read e r) D.≃ test e
  collapse (D.arg (inl _)) r = D.rid
  collapse (D.arg (inr g)) r = old-evidence (evidence r g)
  collapse (D.call A b t) r = D.inside
    (motive-law {σ = owner r} {τ = pin} {ρ = pin} (owner-agrees r) A)
    (collapse b r) (U.collapse t (units r))

  record Service (w : I → Marked) : Set where
    field
      store : I → Fields
      reader : Reader
      exact : ∀ i → test (read reader (store i)) D.≃ show (w i)

  constant : {w : I → Marked} → Service w → ∀ i j → w i ≡ w j
  constant s i j = unique (D.via (D.rev (exact i))
    (D.via (collapse reader (store i))
      (D.via (D.rev (collapse reader (store j))) (exact j))))
    where open Service s

  obstruction : {w : I → Marked} {i j : I} → ¬ (w i ≡ w j) → ¬ Service w
  obstruction {i = i} {j} apart s = apart (constant s i j)

  -- Converse for this raw observation test. With an old method and a
  -- nonempty constant menu the reader can ignore all stored fields.
  private
    fresh : ⊤ → D.Motive (X ⊎ F)
    fresh _ = P.v D.here

    unchanged : ∀ {V} {σ : V → P.Tm V} → (∀ i → σ i ≡ P.v i) →
                ∀ t → P.plug σ t P.≈ t
    unchanged eq (P.v x) rewrite eq x = P.same
    unchanged eq P.pt = P.same
    unchanged eq (P.rec b t) = P.both (unchanged eq b) (unchanged eq t)

    literal : Y → Out → Reader
    literal y = D.sub fresh (λ _ → D.arg (inl y))

    recovers : ∀ y t → test (literal y t) D.≃ t
    recovers y (D.arg tt) = D.rid
    recovers y (D.call A b t) = D.inside
      (P.chain (motive-law {σ = fresh} {τ = pin} {ρ = P.v} (λ _ → P.same) A)
        (unchanged {σ = D.lift P.v} (λ { D.here → refl ; (D.old _) → refl }) A))
      (recovers y b)
      (P.chain (unit-law {σ = fresh} {τ = pin} {ρ = P.v} (λ _ → P.same) t)
        (unchanged {σ = P.v} (λ _ → refl) t))

  fixed : {w : I → Marked} → Y → I → (∀ i j → w i ≡ w j) → Service w
  fixed {w = w} y i eq = record
    { store = λ _ → empty ; reader = literal y (show (w i))
    ; exact = λ j → D.via (collapse (literal y (show (w i))) empty)
        (D.via (recovers y (show (w i))) (cast-out (cong show (eq i j)))) }
    where
    empty : Fields
    empty = record { units = λ _ → P.pt ; evidence = λ _ → D.arg y }

  -- The pair in BranchOpaque.Collision has the very same unmarked
  -- Unit word, so a distinction based only on that word cannot suffice.
  collision : ¬ Service O.Collision.pair
  collision s with constant s fzero (fsuc fzero)
  ... | ()
