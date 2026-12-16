{-# OPTIONS --safe --without-K #-}

module Wall1.SpecializeInspect where

-- Decide whether an open body ignores its bound argument. Equality
-- of arbitrary ambient variables is not required.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Bool using (Bool; false; true)
open import LawV2.GenericSubstitutionNaturality
open import Wall1.SpecializeChange using (project; unmoved)
import Wall1.CompositionSyntax as C
import Wall1.ConsumerSyntax as K

private variable
  V : Set
  t : KTm (Lift V)

data Decision (A : Set) : Set where
  yes : A → Decision A
  no : (A → K.Empty) → Decision A

private
  Seen : Sub V V → Set
  Seen σ = ∀ x → Decision (k-var x ≡ σ x)

  pull : (x : V) (u : KTm V) → k-var (free x) ≡ C.up u → k-var x ≡ u
  pull x (k-var .x) refl = refl

  lifted : {σ : Sub V V} → Seen σ → Seen (lift-sub σ)
  lifted f bound = yes refl
  lifted {σ = σ} f (free x) with f x
  ... | yes p = yes (cong C.up p)
  ... | no h = no (λ e → h (pull x (σ x) e))

  decide : {σ : Sub V V} → Seen σ → (u : KTm V) → Decision (u ≡ subst σ u)
  decide f (k-var x) = f x
  decide f (k-sort _) = yes refl
  decide f (k-global _) = yes refl
  decide f k-unit = yes refl
  decide f k-unit-ty = yes refl
  decide f (k-pi a b) with decide f a | decide (lifted f) b
  ... | yes p | yes q = yes (cong₂ k-pi p q)
  ... | no h | _ = no (λ e → h (l e))
    where
    l : ∀ {i j : KTm _} {x y} → k-pi i x ≡ k-pi j y → i ≡ j
    l refl = refl
  ... | yes _ | no h = no (λ e → h (r e))
    where
    r : ∀ {i j : KTm _} {x y} → k-pi i x ≡ k-pi j y → x ≡ y
    r refl = refl
  decide f (k-sigma a b) with decide f a | decide (lifted f) b
  ... | yes p | yes q = yes (cong₂ k-sigma p q)
  ... | no h | _ = no (λ e → h (l e))
    where
    l : ∀ {i j : KTm _} {x y} → k-sigma i x ≡ k-sigma j y → i ≡ j
    l refl = refl
  ... | yes _ | no h = no (λ e → h (r e))
    where
    r : ∀ {i j : KTm _} {x y} → k-sigma i x ≡ k-sigma j y → x ≡ y
    r refl = refl
  decide f (k-lam a b) with decide f a | decide (lifted f) b
  ... | yes p | yes q = yes (cong₂ k-lam p q)
  ... | no h | _ = no (λ e → h (l e))
    where
    l : ∀ {i j : KTm _} {x y} → k-lam i x ≡ k-lam j y → i ≡ j
    l refl = refl
  ... | yes _ | no h = no (λ e → h (r e))
    where
    r : ∀ {i j : KTm _} {x y} → k-lam i x ≡ k-lam j y → x ≡ y
    r refl = refl
  decide f (k-app a b) with decide f a | decide f b
  ... | yes p | yes q = yes (cong₂ k-app p q)
  ... | no h | _ = no (λ e → h (l e))
    where
    l : ∀ {i j : KTm _} {x y} → k-app i x ≡ k-app j y → i ≡ j
    l refl = refl
  ... | yes _ | no h = no (λ e → h (r e))
    where
    r : ∀ {i j : KTm _} {x y} → k-app i x ≡ k-app j y → x ≡ y
    r refl = refl
  decide f (k-pair a b c) with decide f a | decide f b | decide f c
  ... | yes p | yes q | yes r = yes (cong₃ k-pair p q r)
  ... | no h | _ | _ = no (λ eq → h (get eq))
    where
    get : ∀ {i j a b c d : KTm _} → k-pair i a b ≡ k-pair j c d → i ≡ j
    get refl = refl
  ... | yes _ | no h | _ = no (λ eq → h (get eq))
    where
    get : ∀ {i j a b c d : KTm _} → k-pair i a b ≡ k-pair j c d → a ≡ c
    get refl = refl
  ... | yes _ | yes _ | no h = no (λ eq → h (get eq))
    where
    get : ∀ {i j a b c d : KTm _} → k-pair i a b ≡ k-pair j c d → b ≡ d
    get refl = refl
  decide f (k-fst x) with decide f x
  ... | yes e = yes (cong k-fst e)
  ... | no h = no (λ e → h (get e))
    where
    get : ∀ {a b : KTm _} → k-fst a ≡ k-fst b → a ≡ b
    get refl = refl
  decide f (k-snd x) with decide f x
  ... | yes e = yes (cong k-snd e)
  ... | no h = no (λ e → h (get e))
    where
    get : ∀ {a b : KTm _} → k-snd a ≡ k-snd b → a ≡ b
    get refl = refl

  pin : Sub (Lift V) (Lift V)
  pin = C.up ∘ C.one k-unit

  test : Seen {V = Lift V} pin
  test bound = no (λ ())
  test (free x) = yes refl

check : (t : KTm (Lift V)) → Decision (t ≡ project t)
check t with decide {σ = pin} test t
... | yes e = yes (trans e (sym (rename-subst-fusion free (C.one k-unit) t)))
... | no h = no (λ e → h (trans e (rename-subst-fusion free (C.one k-unit) t)))

-- A reader of the normalized, specialized motive.
frozen : KTm V → Bool
frozen (k-lam _ t) with check t
... | yes _ = true
... | no _ = false
frozen _ = false

depends : (t ≡ project t → K.Empty) → frozen (k-lam k-unit-ty t) ≡ false
depends {t = t} h with check t
... | yes e with h e
...   | ()
depends {t = t} h | no _ = refl

closed : ∀ (t : KTm (Lift V)) → frozen (k-lam k-unit-ty (project t)) ≡ true
closed t with check (project t)
... | yes _ = refl
... | no h with h (unmoved (C.cut k-unit t))
...   | ()
