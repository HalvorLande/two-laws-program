{-# OPTIONS --safe --without-K #-}

-- Classification at every fixed method. The recoding hypothesis
-- compares endpoint fibres even across different predicates. It is
-- stronger than ambient reindexing and weaker than all fibre maps.
module Wall1.ReadoutModelFinite where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import LawV2.SelfContainmentGenerativity using
  (⊥; ¬_; ⊥-elim; Fin; fsuc; fzero; fzero≠fsuc; cong; trans; sym; Iso; iso; iso-to-inj)
open Iso
open import Wall1.ActionBare using (first; last; swap; equivariant)
open import Wall1.ReadoutModel using
  (Bit; Action; Motive; Method; choose; reset; module Table)

private
  variable
    n : Nat
    X Y Z : Set

  id : Iso X X
  id = iso (λ x → x) (λ x → x) (λ _ → refl) (λ _ → refl)

  after : Iso Y Z → Iso X Y → Iso X Z
  after g f = iso (λ x → to g (to f x)) (λ z → from f (from g z))
    (λ z → trans (cong (to g) (to-from f (from g z))) (to-from g z))
    (λ x → trans (cong (from f) (from-to g (to f x))) (from-to f x))

  lift : (Fin n → Fin n) → Fin (suc n) → Fin (suc n)
  lift f fzero = fzero
  lift f (fsuc x) = fsuc (f x)

  raised : Iso (Fin n) (Fin n) → Iso (Fin (suc n)) (Fin (suc n))
  raised e = iso (lift (to e)) (lift (from e))
    (λ { fzero → refl ; (fsuc x) → cong fsuc (to-from e x) })
    (λ { fzero → refl ; (fsuc x) → cong fsuc (from-to e x) })

  flip : Fin (suc (suc n)) → Fin (suc (suc n))
  flip fzero = fsuc fzero
  flip (fsuc fzero) = fzero
  flip (fsuc (fsuc i)) = fsuc (fsuc i)

  twice : ∀ (x : Fin (suc (suc n))) → flip (flip x) ≡ x
  twice fzero = refl
  twice (fsuc fzero) = refl
  twice (fsuc (fsuc i)) = refl

  switch : Iso (Fin (suc (suc n))) (Fin (suc (suc n)))
  switch = iso flip flip twice twice

  reach : (x : Fin (suc n)) → Σ (Iso (Fin (suc n)) (Fin (suc n))) (λ e → to e fzero ≡ x)
  reach fzero = id , refl
  reach {suc n} (fsuc x) with reach x
  ... | e , p = after (raised e) switch , cong fsuc p

  no-fixed : (x : Fin (suc (suc n))) →
             (∀ (e : Iso _ _) → to e x ≡ x) → ⊥
  no-fixed fzero h = fzero≠fsuc (sym (h switch))
  no-fixed (fsuc i) h with reach (fsuc i)
  ... | e , p = fzero≠fsuc (iso-to-inj e (trans p (sym (h e))))

Auto : (Fin n → Fin n) → Set
Auto f = ∀ (e : Iso _ _) x → to e (f x) ≡ f (to e x)

-- The stabilizer of the first point moves all other elements as
-- soon as there are at least three. Transitivity finishes the proof.
large : (f : Fin (suc (suc (suc n))) → Fin (suc (suc (suc n)))) →
        Auto f → ∀ x → f x ≡ x
large {n} f h x with reach x
... | e , p = trans (cong f (sym p))
  (trans (sym (h e fzero)) (trans (cong (to e) base) p))
  where
  base : f fzero ≡ fzero
  base with f fzero in eq
  ... | fzero = refl
  ... | fsuc i = ⊥-elim (no-fixed i fixed)
    where
    fixed : ∀ (d : Iso _ _) → to d i ≡ i
    fixed d = cancel (trans (cong (to (raised d)) (sym eq)) (trans (h (raised d) fzero) eq))
      where
      cancel : ∀ {x y : Fin (suc (suc n))} → fsuc x ≡ fsuc y → x ≡ y
      cancel refl = refl

private
  small : (f : Fin 1 → Fin 1) → ∀ x → f x ≡ x
  small f fzero with f fzero
  ... | fzero = refl

  binary : (f : Bit → Bit) → Auto f → ∀ x → f x ≡ choose (f first) 2 x
  binary f h fzero with f first
  ... | fzero = refl
  ... | fsuc fzero = refl
  binary f h (fsuc fzero) = trans (sym (h switch first)) (end (f first))
    where
    end : ∀ u → flip u ≡ choose u 2 last
    end fzero = refl
    end (fsuc fzero) = refl

  idle : (k : Bit) → ∀ m → ¬ (m ≡ 2) → (x : Fin m) → choose k m x ≡ x
  idle fzero _ _ _ = refl
  idle (fsuc fzero) 1 _ _ = refl
  idle (fsuc fzero) 2 p _ = ⊥-elim (p refl)
  idle (fsuc fzero) (suc (suc (suc n))) _ _ = refl

-- The residual bit is indexed by the method, not by the predicate.
Mask = (P : Motive) → Method P → Bit

decode : Action → Mask
decode β P y = β P y (λ _ → 2) first

encode : Mask → Action
encode m P y Q = choose (m P y) (Q y)

roundtrip : (m : Mask) → ∀ P y → decode (encode m) P y ≡ m P y
roundtrip m P y with m P y
... | fzero = refl
... | fsuc fzero = refl

Recodes : Action → Set
Recodes β = ∀ P y Q D (e : Iso (Fin (Q y)) (Fin (D y))) x →
  to e (β P y Q x) ≡ β P y D (to e x)

recodes : ∀ m → Recodes (encode m)
recodes m P y Q D e x with m P y
... | fzero = refl
... | fsuc fzero = equivariant e x

module Classify (β : Action) (h : Recodes β) where
  private
    theory : ∀ P y n x → β P y (λ _ → n) x ≡ choose (decode β P y) n x
    theory P y 1 x = trans (small (β P y (λ _ → 1)) x)
      (sym (idle (decode β P y) 1 (λ ()) x))
    theory P y 2 x = binary (β P y (λ _ → 2)) (h P y (λ _ → 2) (λ _ → 2)) x
    theory P y (suc (suc (suc n))) x =
      trans (large (β P y (λ _ → suc (suc (suc n))))
        (h P y (λ _ → suc (suc (suc n))) (λ _ → suc (suc (suc n)))) x)
        (sym (idle (decode β P y) _ (λ ()) x))

  exact : ∀ P y Q x → β P y Q x ≡ encode (decode β) P y Q x
  exact P y Q x = trans (h P y Q (λ _ → Q y) id x) (theory P y (Q y) x)

  fixed : ∀ P y Q → ¬ (Q y ≡ 2) → ∀ x → β P y Q x ≡ x
  fixed P y Q p x = trans (exact P y Q x) (idle (decode β P y) (Q y) p x)

  -- The single binary point determines the action on every predicate.
  same : ∀ P y z → decode β P y ≡ decode β P z →
         ∀ n x → β P y (λ _ → n) x ≡ β P z (λ _ → n) x
  same P y z p n x = trans (theory P y n x)
    (trans (cong (λ b → choose b n x) p) (sym (theory P z n x)))

  equivalent : ∀ P y z Q D (e : Iso (Fin (Q y)) (Fin (D z))) →
               decode β P y ≡ decode β P z → ∀ x →
               to e (β P y Q x) ≡ β P z D (to e x)
  equivalent P y z Q D e p x = trans (cong (to e) (exact P y Q x))
    (trans (recodes (decode β) P y Q (λ _ → D z) e x)
      (trans (cong (λ b → choose b (D z) (to e x)) p)
        (sym (exact P z D (to e x)))))

  identity : ∀ P y → decode β P y ≡ first → ∀ Q x → β P y Q x ≡ x
  identity P y eq Q x = trans (exact P y Q x) (cong (λ b → choose b (Q y) x) eq)

-- At a fixed method the only extra test required for full fibre-map
-- naturality, given recoding, is the constant reset on the binary fibre.
module Law (β : Action) (P : Motive) (y : Method P) where
  Resets = ∀ d → β P y (λ _ → 2) (reset d) ≡ reset (β P y (λ _ → 2) d)
  Natural = ∀ Q D (f : ∀ u → Fin (Q u) → Fin (D u)) x →
    β P y D (f y x) ≡ f y (β P y Q x)
  Identity = ∀ Q x → β P y Q x ≡ x

  needed : Natural → Resets
  needed m d = m (λ _ → 2) (λ _ → 2) (λ _ → reset) d

  enough : Recodes β → Resets → Identity
  enough h r = Classify.identity β h P y (r first)

  commutes : Identity → Natural
  commutes i Q D f x = trans (i D (f y x)) (sym (cong (f y) (i Q x)))
