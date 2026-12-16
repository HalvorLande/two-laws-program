{-# OPTIONS --safe --without-K #-}

-- Actual capture-avoiding plugging on typed presentations. The
-- numerical action fixes v,w and looks up the chosen formal input.
module Wall1.ReadoutRankCut where

open import Wall1.ReturnSyntax
open import Wall1.ReadoutLiteral
open import Wall1.ReadoutRank
open import Wall1.TransportAnchor using (pi; lam; app; sigma; pair; fst; snd)
open import Agda.Builtin.Equality using (_≡_; refl)
open import LawV2.SelfContainmentGenerativity using
  (Fin; ⊥; ⊥-elim; fzero; fsuc; cong; trans; sym; subst)

private variable
  m n k : Nat
  p : Policy

-- Telescope order is oldest first. The index fzero names the
-- rightmost argument, in accordance with the syntax of locals.
private
  snoc : List Expr → Expr → List Expr
  snoc [] a = a ∷ []
  snoc (x ∷ xs) a = x ∷ snoc xs a

  telescope : Nat → List Expr
  telescope zero = []
  telescope (suc n) = snoc (telescope n) A

  added : ∀ Δ As → extend Δ (snoc As A) ≡ (extend Δ As ▹ A)
  added Δ [] = refl
  added Δ (B ∷ As) = added (Δ ▹ B) As

  shape : ∀ n → params (telescope n) ≡ inputs n
  shape zero = refl
  shape (suc n) = trans (added nil (telescope n)) (cong (_▹ A) (shape n))

  all : ∀ {As as ρ} {t : Term p m} → Args p Γ (inputs m) ρ As as →
        Args p Γ (inputs m) ρ (snoc As A) (snoc as (raw t))
  all {t = t} done = more (typed t) done
  all {t = t} (more d a) = more d (all {t = t} a)

  supplied : ∀ ρ as a i → load ρ (snoc as a) i ≡ push a (load ρ as) i
  supplied ρ [] a i = refl
  supplied ρ (x ∷ xs) a i = supplied (push x ρ) xs a i

Vector : Policy → Nat → Nat → Set
Vector p n m = Fin n → Term p m

list : Vector p n m → List Expr
list {n = zero} σ = []
list {n = suc n} σ = snoc (list (λ i → σ (fsuc i))) (raw (σ fzero))

valid : (σ : Vector p n m) → Args p Γ (inputs m) pad (telescope n) (list σ)
valid {n = zero} σ = done
valid {n = suc n} σ = all {t = σ fzero} (valid (λ i → σ (fsuc i)))

get : (σ : Vector p n m) (i : Fin n) → load pad (list σ) (index i) ≡ raw (σ i)
get {n = suc n} σ fzero = supplied pad (list (λ i → σ (fsuc i))) (raw (σ fzero)) zero
get {n = suc n} σ (fsuc i) = trans
  (supplied pad (list (λ i → σ (fsuc i))) (raw (σ fzero)) (suc (index i)))
  (get (λ j → σ (fsuc j)) i)

compose : Vector p n m → Term p n → Term p m
compose {p = p} {n = n} σ t = term (apply (raw t) (list σ))
  (locals {As = telescope n} {e = raw t} {A = A}
    (subst (λ Δ → Der p Γ Δ (raw t) A) (sym (shape n)) (typed t)) (valid σ))

-- For arbitrary open templates, even before scoping, only the
-- method branch can influence the output after plugging.
trace : ∀ ρ e → pick (plug ρ e) ≡ pick (plug ρ (pick e))
trace ρ (local i) = refl
trace ρ (meta i as) = refl
trace ρ (elim B b t) = trace ρ b
trace ρ (sort i) = refl
trace ρ point = refl
trace ρ unit-type = refl
trace ρ (pi _ _) = refl
trace ρ (lam _ _) = refl
trace ρ (app _ _) = refl
trace ρ (sigma _ _) = refl
trace ρ (pair _ _ _) = refl
trace ρ (fst _) = refl
trace ρ (snd _) = refl

bind : (Fin n → Code m) → Code n → Code m
bind f fzero = fzero
bind f (fsuc fzero) = fsuc fzero
bind f (fsuc (fsuc i)) = f i

codes : Vector p n m → Fin n → Code m
codes σ i = rank (σ i)

private
  realize : (σ : Vector p n m) (i : Code n) →
            pick (apply (atom i) (list σ)) ≡ atom (bind (codes σ) i)
  realize σ fzero = refl
  realize σ (fsuc fzero) = refl
  realize σ (fsuc (fsuc i)) = trans (cong pick (get σ i)) (sym (points (σ i)))

evaluate : ∀ (σ : Vector p n m) t →
           rank (compose σ t) ≡ bind (codes σ) (rank t)
evaluate σ t = separate {x = rank (compose σ t)} {bind (codes σ) (rank t)}
  (trans (points (compose σ t))
    (trans (trace (load pad (list σ)) (raw t))
      (trans (cong (λ a → pick (apply a (list σ))) (sym (points t)))
        (realize σ (rank t)))))

input : Fin n → Term p n
input i = decode (fsuc (fsuc i))

identity : ∀ (t : Term p n) → raw (compose input t) ≈ raw t
identity {p = p} {n = n} t = exact (compose input t) t (trans (evaluate input t) (keep (rank t)))
  where
  keep : ∀ i → bind (codes (input {n = n} {p = p})) i ≡ i
  keep fzero = refl
  keep (fsuc fzero) = refl
  keep (fsuc (fsuc i)) = onto p (fsuc (fsuc i))

-- This uses the equality of answers, without assuming strict
-- syntactic associativity of the padded argument lists.
associative : ∀ (σ : Vector p n m) (τ : Vector p m k) t →
  raw (compose τ (compose σ t)) ≈ raw (compose (λ i → compose τ (σ i)) t)
associative σ τ t = exact (compose τ (compose σ t)) (compose ρ t)
  (trans (evaluate τ (compose σ t)) (trans (cong (bind (codes τ)) (evaluate σ t))
    (trans (go (rank t)) (sym (evaluate ρ t)))))
  where
  ρ = λ i → compose τ (σ i)
  go : ∀ i → bind (codes τ) (bind (codes σ) i) ≡ bind (codes ρ) i
  go fzero = refl
  go (fsuc fzero) = refl
  go (fsuc (fsuc i)) = sym (evaluate τ (σ i))

-- Replacing the two named data by arbitrary checked closed answers
-- is a genuine typed cut, with the predicate retained.
module Replace (s t : Term p zero) where
  δ : Images
  δ zero = meta zero (local zero ∷ [])
  δ 1 = raw s
  δ 2 = raw t
  δ (suc (suc (suc i))) = point

  map : MapTo p Γ Γ δ
  map = bodies λ
    { last → typed t
    ; (old last) → typed s
    ; (old (old last)) → call (old (old last)) (more (var here) done)
    ; (old (old (old ()))) }

  same-inputs : ∀ n → inputs n ≡ image δ (inputs n)
  same-inputs zero = refl
  same-inputs (suc n) = cong (_▹ A) (same-inputs n)

  replace : Term p n → Term p n
  replace {n} u = term (act δ (raw u)) (cut (typed u) map (same-inputs n))

  embed : Code 0 → Code n
  embed fzero = fzero
  embed (fsuc fzero) = fsuc fzero

  action : Code n → Code n
  action fzero = embed (rank s)
  action (fsuc fzero) = embed (rank t)
  action (fsuc (fsuc i)) = fsuc (fsuc i)

  private
    closed : ∀ as (i : Code zero) → pick (apply (atom i) as) ≡ atom (embed {n} i)
    closed as fzero = refl
    closed as (fsuc fzero) = refl

    constant : ∀ as (b : Term p zero) → pick (apply (raw b) as) ≡ atom (embed {n} (rank b))
    constant as b = trans (trace (load pad as) (raw b)) (trans
      (cong (λ a → pick (apply a as)) (sym (points b))) (closed as (rank b)))

    absurd : ∀ (i : Code n) → point ≡ atom i → ⊥
    absurd fzero ()
    absurd (fsuc fzero) ()
    absurd (fsuc (fsuc i)) ()

    step : ∀ e (i : Code n) → pick e ≡ atom i → pick (act δ e) ≡ atom (action i)
    step (elim B b u) i h = step b i h
    step (local j) (fsuc (fsuc i)) h = h
    step (meta 1 as) fzero h = constant (acts δ as) s
    step (meta 2 as) (fsuc fzero) h = constant (acts δ as) t
    step (sort _) i h = ⊥-elim (absurd i h)
    step unit-type i h = ⊥-elim (absurd i h)
    step point i h = ⊥-elim (absurd i h)
    step (pi _ _) i h = ⊥-elim (absurd i h)
    step (lam _ _) i h = ⊥-elim (absurd i h)
    step (app _ _) i h = ⊥-elim (absurd i h)
    step (sigma _ _) i h = ⊥-elim (absurd i h)
    step (pair _ _ _) i h = ⊥-elim (absurd i h)
    step (fst _) i h = ⊥-elim (absurd i h)
    step (snd _) i h = ⊥-elim (absurd i h)

  code : ∀ (u : Term p n) → rank (replace u) ≡ action (rank u)
  code u = separate {x = rank (replace u)} {action (rank u)}
    (trans (points (replace u)) (step (raw u) (rank u) (sym (points u))))
