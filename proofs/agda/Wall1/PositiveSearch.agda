{-# OPTIONS --safe --without-K #-}

-- Search a finite menu for an equation holding at the proposed live
-- reply H and failing at the point. Both sides can be arbitrarily
-- large. Only the subtrees of H and of the given fields are visited.
module Wall1.PositiveSearch where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Sigma using (Σ; _,_; fst)
open import Agda.Builtin.Unit using (tt)
open import LawV2.SelfContainmentGenerativity using
  (Fin; fzero; fsuc; ¬_; ⊥; ⊥-elim; _⊎_; inl; inr; _×_; _,_)
open import Wall1.UnitFactors using (Form; pt; up; Live; eye; pad; fork)
open import Wall1.DirectedEvidence using (Dec)
open import Wall1.PositiveFields using (module Menu)
open import Wall1.RetentionView using (eq; equal)

private
  variable
    P Q : Set
    n : Nat

  map-dec : (P → Q) → (Q → P) → Dec P → Dec Q
  map-dec f g (inl p) = inl (f p)
  map-dec f g (inr no) = inr (λ q → no (g q))

  either : Dec P → Dec Q → Dec (P ⊎ Q)
  either (inl p) _ = inl (inl p)
  either (inr _) (inl q) = inl (inr q)
  either (inr no) (inr no′) = inr (λ { (inl p) → no p ; (inr q) → no′ q })

  both : Dec P → Dec Q → Dec (P × Q)
  both (inl p) (inl q) = inl (p , q)
  both (inr no) _ = inr (λ { (p , q) → no p })
  both _ (inr no) = inr (λ { (p , q) → no q })

  find : (P : Fin n → Set) → (∀ i → Dec (P i)) → Dec (Σ (Fin n) P)
  find {zero} P test = inr (λ { (() , _) })
  find {suc n} P test with test fzero
  ... | inl p = inl (fzero , p)
  ... | inr no with find (λ i → P (fsuc i)) (λ i → test (fsuc i))
  ...   | inl (i , p) = inl (fsuc i , p)
  ...   | inr missing = inr (λ { (fzero , p) → no p
                                ; (fsuc i , p) → missing (i , p) })

module _ {n : Nat} (C : Fin n → Form) (H : Live) where
  open Menu C H

  private
    -- Keep both possibilities. Finding a field-only construction
    -- must not discard a different one that uses the answer.
    Plain Marked Copied : Live → Set
    Plain t = Σ (Build t) λ p → ¬ Uses p
    Marked t = Σ (Build t) Uses
    Copied t = Σ (Fin n) λ i → C i ≡ up t

    PlainChildren MarkedChildren : Live → Set
    PlainChildren eye = ⊥
    PlainChildren (pad a) = Plain a
    PlainChildren (fork a b) = Plain a × Plain b
    MarkedChildren eye = ⊥
    MarkedChildren (pad a) = Marked a
    MarkedChildren (fork a b) = (Marked a × Build b) ⊎ (Build a × Marked b)

    plain-out : ∀ {t} → Plain t → Copied t ⊎ PlainChildren t
    plain-out (supply , no) = ⊥-elim (no tt)
    plain-out (copy i e , _) = inl (i , e)
    plain-out (wrap p , no) = inr (p , no)
    plain-out (fork′ p q , no) =
      inr ((p , (λ u → no (inl u))) , (q , (λ v → no (inr v))))

    plain-in : ∀ t → Copied t ⊎ PlainChildren t → Plain t
    plain-in t (inl (i , e)) = copy i e , (λ ())
    plain-in eye (inr ())
    plain-in (pad a) (inr (p , no)) = wrap p , no
    plain-in (fork a b) (inr ((p , no) , (q , no′))) =
      fork′ p q , (λ { (inl u) → no u ; (inr v) → no′ v })

    marked-out : ∀ {t} → Marked t → (H ≡ t) ⊎ MarkedChildren t
    marked-out (supply , _) = inl refl
    marked-out (copy _ _ , ())
    marked-out (wrap p , u) = inr (p , u)
    marked-out (fork′ p q , inl u) = inr (inl ((p , u) , q))
    marked-out (fork′ p q , inr v) = inr (inr (p , (q , v)))

    marked-in : ∀ t → (H ≡ t) ⊎ MarkedChildren t → Marked t
    marked-in .H (inl refl) = supply , tt
    marked-in eye (inr ())
    marked-in (pad a) (inr (p , u)) = wrap p , u
    marked-in (fork a b) (inr (inl ((p , u) , q))) = fork′ p q , inl u
    marked-in (fork a b) (inr (inr (p , (q , v)))) = fork′ p q , inr v

    record Result (t : Live) : Set where
      constructor result
      field
        plain : Dec (Plain t)
        marked : Dec (Marked t)

      -- If one branch witnesses use, the other has no restriction.
      any : Dec (Build t)
      any = map-dec choose classify (either plain marked)
        where
        choose : Plain t ⊎ Marked t → Build t
        choose (inl p) = fst p
        choose (inr p) = fst p
        classify : Build t → Plain t ⊎ Marked t
        classify p with used p
        ... | inl u = inr (p , u)
        ... | inr no = inl (p , no)
    open Result

    finish : ∀ t → Dec (PlainChildren t) → Dec (MarkedChildren t) → Result t
    finish t p q = result
      (map-dec (plain-in t) plain-out
        (either (find (λ i → C i ≡ up t) (λ i → equal (C i) (up t))) p))
      (map-dec (marked-in t) marked-out (either (eq H t) q))

    search : ∀ t → Result t
    search eye = finish eye (inr (λ ())) (inr (λ ()))
    search (pad a) with search a
    ... | r = finish (pad a) (plain r) (marked r)
    search (fork a b) with search a | search b
    ... | r | s = finish (fork a b) (both (plain r) (plain s))
      (either (both (marked r) (any s)) (both (any r) (marked s)))

  direct : Dec Direct
  direct = plain (search H)

  encoded : ∀ x → Dec (Encoded x)
  encoded pt = inr (λ ())
  encoded (up t) = marked (search t)

  criterion : Dec Criterion
  criterion = either direct (find (λ i → Encoded (C i)) (λ i → encoded (C i)))

  strict : Dec Strict
  strict = map-dec sufficient necessary criterion

-- Reduction checks at a fixed reply H = R(*,z). In the last example
-- H occurs literally inside a field, yet the other child z cannot
-- be reconstructed. There is no operation for opening a stored tree.
private
  success : Dec P → Bool
  success (inl _) = true
  success (inr _) = false

  none : Fin zero → Form
  none ()

  single : Live → Fin 1 → Form
  single t _ = up t

  h : Live
  h = pad eye

  no-fields : success (strict none h) ≡ false
  no-fields = refl

  direct-only : success (direct (single eye) h) ≡ true
  direct-only = refl

  no-direct : success (direct (single (fork h h)) h) ≡ false
  no-direct = refl

  two-uses : success (strict (single (fork h h)) h) ≡ true
  two-uses = refl

  hidden-child : success (strict (single (fork h eye)) h) ≡ false
  hidden-child = refl
