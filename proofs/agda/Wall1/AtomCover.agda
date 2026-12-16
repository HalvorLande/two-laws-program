{-# OPTIONS --safe --without-K #-}

-- After erasing the old mark, a non-point term with one selector
-- restricts that selector's value at (*,*) whenever its terminal
-- answer is fixed. The finite cover depends only on that answer.
module Wall1.AtomCover where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import LawV2.SelfContainmentGenerativity using
  (Fin; fzero; fsuc; _⊎_; inl; inr; ¬_; ⊥-elim; subst)
open import Wall1.OpenNormalization
open import Wall1.SelectorCost using (size; _∈_) renaming (here to now; there to later)
import Wall1.ContextualReceipt as C

private
  module V = C.Verification

  variable
    a b c d t u : Term zero
    xs ys : List (Term zero)

infix 4 _⊲_
data _⊲_ (t : Term zero) : Term zero → Set where
  here : t ⊲ t
  left : ∀ {a b} → t ⊲ a → t ⊲ R a b
  right : ∀ {a b} → t ⊲ b → t ⊲ R a b

private
  -- A body at the actual arguments either agrees with its value at
  -- the two points or has a non-point result containing the seed.
  -- Non-pointness ensures an enclosing R cannot erase the occurrence.
  data Tracks (u a b : Term zero) : Set where
    agrees : a ≡ b → Tracks u a b
    contains : u ⊲ a → ¬ (a ≡ star) → Tracks u a b

  input : u ⊲ a → Tracks u a star
  input {a = star} m = agrees refl
  input {a = z} m = contains m (λ ())
  input {a = R _ _} m = contains m (λ ())

  on-left : ∀ a b → u ⊲ a → u ⊲ contract a b
  on-left a star m = m
  on-left a z m = left m
  on-left a (R _ _) m = left m

  on-right : ∀ a b → a ≡ star → u ⊲ b → u ⊲ contract a b
  on-right .star star refl m = m
  on-right a z _ m = right m
  on-right a (R _ _) _ m = right m

  combine : Tracks u a c → Tracks u b d → Tracks u (contract a b) (contract c d)
  combine (agrees refl) (agrees refl) = agrees refl
  combine {b = star} (contains p nz) (agrees refl) = contains p nz
  combine {b = z} (contains p nz) (agrees refl) = contains (left p) (λ ())
  combine {b = R _ _} (contains p nz) (agrees refl) = contains (left p) (λ ())
  combine {b = star} _ (contains q nz) = ⊥-elim (nz refl)
  combine {b = z} _ (contains q nz) = contains (right q) (λ ())
  combine {b = R _ _} _ (contains q nz) = contains (right q) (λ ())

  walk : ∀ (A : Body zero) a b → Tracks u (nf a) star → Tracks u (nf b) star →
         Tracks u (nf (apply A a b)) (nf (apply A star star))
  walk first a b h k = h
  walk second a b h k = k
  walk point a b h k = agrees refl
  walk neutral a b h k = agrees refl
  walk (rec A B) a b h k = combine (walk A a b h k) (walk B a b h k)

  found : Tracks u a u → u ⊲ a
  found (agrees refl) = here
  found (contains p _) = p

  seed : Sub 1 zero → Term zero
  seed σ = apply (body σ fzero) star star

  answer : Sub 1 zero → Term 1 → Term zero
  answer σ y = sub σ (sub V.forget y)

  View : Term 1 → Sub 1 zero → Set
  View y σ = (sub V.forget y ≈ star) ⊎ (nf (seed σ) ⊲ nf (answer σ y))

  argument : ∀ y σ → View y σ → Tracks (nf (seed σ)) (nf (answer σ y)) star
  argument y σ (inl p) = agrees (sound (along σ p))
  argument y σ (inr m) = input m

  trace : ∀ y σ → View y σ
  trace star σ = inl same
  trace z σ = inl same
  trace (R x y) σ with trace x σ | trace y σ
  ... | inl p | inl q = inl (join (under p q) (beta star))
  ... | inr m | _ = inr (on-left (nf (answer σ x)) (nf (answer σ y)) m)
  ... | inl p | inr m = inr (on-right (nf (answer σ x)) (nf (answer σ y))
                                     (sound (along σ p)) m)
  trace (ask fzero x y) σ =
    inr (found (walk (body σ fzero) (answer σ x) (answer σ y)
                (argument x σ (trace x σ)) (argument y σ (trace y σ))))

subtree-live : (y : Term 1) → ¬ (sub V.forget y ≈ star) → (b : Term zero) →
               (σ : Sub 1 zero) → sub σ (sub V.forget y) ≈ b →
               nf (apply (body σ fzero) star star) ⊲ nf b
subtree-live y live b σ e with trace y σ
... | inl p = ⊥-elim (live p)
... | inr m = subst (nf (seed σ) ⊲_) (sound e) m

subtree : (y : Term 1) → (b : Term zero) → ¬ (b ≈ star) →
          (σ : Sub 1 zero) → sub σ (sub V.forget y) ≈ b →
          nf (apply (body σ fzero) star star) ⊲ nf b
subtree y b nz σ e = subtree-live y (λ p → nz (join (back e) (along σ p))) b σ e

-- If the selector sends (*,*) to the point, every erased input
-- evaluates to the point. Thus for non-point answers only non-point
-- subtrees are possible, even if the answer has some point leaves.
collapse : (σ : Sub 1 zero) → apply (body σ fzero) star star ≈ star →
           (y : Term 1) → sub σ (sub V.forget y) ≈ star
collapse σ h star = same
collapse σ h z = same
collapse σ h (R x y) = join (under (collapse σ h x) (collapse σ h y)) (beta star)
collapse σ h (ask fzero x y) =
  join (respects (body σ fzero) (collapse σ h x) (collapse σ h y)) h

nonpoint-seed : (y : Term 1) → (b : Term zero) → ¬ (b ≈ star) →
                (σ : Sub 1 zero) → sub σ (sub V.forget y) ≈ b →
                ¬ (apply (body σ fzero) star star ≈ star)
nonpoint-seed y b nz σ e h = nz (join (back e) (collapse σ h y))

private
  infixr 5 _++_
  _++_ : List (Term zero) → List (Term zero) → List (Term zero)
  [] ++ ys = ys
  (a ∷ xs) ++ ys = a ∷ (xs ++ ys)

  lhs : ∀ ys → t ∈ xs → t ∈ (xs ++ ys)
  lhs ys now = now
  lhs ys (later m) = later (lhs ys m)

  rhs : ∀ xs → t ∈ ys → t ∈ (xs ++ ys)
  rhs [] m = m
  rhs (_ ∷ xs) m = later (rhs xs m)

  -- Enumerate one entry for each node of the normalized answer.
  menu : Term zero → List (Term zero)
  menu star = star ∷ []
  menu z = z ∷ []
  menu (R a b) = R a b ∷ (menu a ++ menu b)

  covered : t ⊲ a → t ∈ menu a
  covered {a = star} here = now
  covered {a = z} here = now
  covered {a = R _ _} here = now
  covered (left {b = b} p) = later (lhs (menu b) (covered p))
  covered (right {a = a} p) = later (rhs (menu a) (covered p))

  get : (xs : List (Term zero)) → Fin (size xs) → Term zero
  get (a ∷ _) fzero = a
  get (_ ∷ xs) (fsuc i) = get xs i

  locate : t ∈ xs → Σ (Fin (size xs)) (λ i → get xs i ≡ t)
  locate now = fzero , refl
  locate (later m) with locate m
  ... | i , e = fsuc i , e

seeds : (y : Term 1) → ¬ (sub V.forget y ≈ star) → (b : Term zero) →
        Σ Nat λ k → Σ (Fin k → Term zero) λ choices →
        (σ : Sub 1 zero) → sub σ (sub V.forget y) ≈ b →
        Σ (Fin k) λ j → choices j ≈ apply (body σ fzero) star star
seeds y live b = size entries , get entries , cover
  where
  entries = menu (nf b)
  cover : (σ : Sub 1 zero) → answer σ y ≈ b →
          Σ (Fin (size entries)) λ j → get entries j ≈ seed σ
  cover σ e with locate (covered (subtree-live y live b σ e))
  ... | j , eq = j , join (identical eq) (back (reduces (seed σ)))
