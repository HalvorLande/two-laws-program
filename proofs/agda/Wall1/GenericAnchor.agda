{-# OPTIONS --safe --without-K #-}

module Wall1.GenericAnchor where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.GenericSubstitutionNaturality
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Wall1.ForkTree
open import Wall1.ForkSyntax using (Live; root; left; right)

open import Wall1.GenericMark using (Threshold; threshold; near; before; less; _or_)
open import Wall1.GenericFixed using (Same)
import Wall1.CompositionSyntax as C

-- Only examine application nodes down to a known depth.
-- A marker is a point in the first copy, replaced by something
-- other than the point in the second. No comparison of names.
private variable
  V W : Set
  t s : Tree
  x : KTm W
  n : Nat

private
  changed : Nat → KTm V → KTm V → Bool
  changed n k-unit k-unit = false
  changed n k-unit _ = true
  changed (suc n) (k-app a b) (k-app c d) = changed n a c or changed n b d
  changed _ _ _ = false

  same : (n : Nat) (y : KTm V) → changed n y y ≡ false
  same n k-unit = refl
  same zero (k-app a b) = refl
  same (suc n) (k-app a b) = cong₂ _or_ (same n a) (same n b)
  same n (k-sort _) = refl
  same n (k-var x) = refl
  same n (k-global _) = refl
  same n (k-pi _ _) = refl
  same n (k-sigma _ _) = refl
  same n (k-lam A b) = refl
  same n (k-pair A a b) = refl
  same n (k-fst _) = refl
  same n (k-snd _) = refl
  same n k-unit-ty = refl

  looks : (x : KTm V) → changed 0 k-unit x ≡ true →
          (n : Nat) (a : Tree) → changed n (eval a k-unit) (eval a x) ≡ near n a
  looks x h n hole = leaf x h n
    where
    leaf : (x : KTm _) → changed 0 k-unit x ≡ true → (n : Nat) → changed n k-unit x ≡ true
    leaf k-unit ()
    leaf (k-sort _) h n = refl
    leaf (k-var x) h n = refl
    leaf (k-global _) h n = refl
    leaf (k-pi _ _) h n = refl
    leaf (k-sigma _ _) h n = refl
    leaf (k-lam A b) h n = refl
    leaf (k-app _ _) h n = refl
    leaf (k-pair A a b) h n = refl
    leaf (k-fst _) h n = refl
    leaf (k-snd _) h n = refl
    leaf k-unit-ty h n = refl
  looks x h n point = refl
  looks x h zero (fork a b) = refl
  looks x h (suc zero) (fork a b) = looks x h 0 b
  looks x h (suc (suc zero)) (fork a b) = cong₂ _or_ (looks x h 0 a) (looks x h 1 b)
  looks x h (suc (suc (suc n))) (fork a b) =
    cong₂ _or_ (looks x h (suc n) a) (looks x h (suc (suc n)) b)

  point? : (x : KTm V) → changed 0 k-unit x ≡ false → x ≡ k-unit
  point? k-unit _ = refl
  point? (k-sort _) ()
  point? (k-var x) ()
  point? (k-global _) ()
  point? (k-pi _ _) ()
  point? (k-sigma _ _) ()
  point? (k-lam A b) ()
  point? (k-app _ _) ()
  point? (k-pair A a b) ()
  point? (k-fst _) ()
  point? (k-snd _) ()
  point? k-unit-ty ()

  miss : (x : KTm V) (t : Tree) (n : Nat) → near n t ≡ false →
         changed n (eval t k-unit) (eval t x) ≡ false
  miss x t n h with changed 0 k-unit x in e
  ... | true = trans (looks x e n t) h
  ... | false rewrite point? x e = same n (eval t k-unit)

  -- One triple of substitutions. Each entry either passes a
  -- variable through or changes a common tree around the argument.
  data Entry (t s : Tree) (x : KTm V) : KTm V → KTm V → KTm V → Set where
    name : ∀ i → Entry t s x (k-var i) (k-var i) (k-var i)
    mark : Entry t s x (eval t k-unit) (eval t x) (eval s x)

  Issued : ∀ t s (x : KTm W) → Sub V W → Sub V W → Sub V W → Set
  Issued t s x σ τ ρ = ∀ i → Entry t s x (σ i) (τ i) (ρ i)

  variable σ τ ρ : Sub V W

  up-eval : (t : Tree) (a : KTm V) → C.up (eval t a) ≡ eval t (C.up a)
  up-eval hole a = refl
  up-eval point a = refl
  up-eval (fork t s) a = cong₂ op (up-eval t a) (up-eval s a)

  up : ∀ {V W : Set} {t s : Tree} {x : KTm W} {σ τ ρ : Sub V W} →
       Issued t s x σ τ ρ → Issued t s (C.up x) (lift-sub σ) (lift-sub τ) (lift-sub ρ)
  up {W = W} {t = t} {s = s} {x = x} h = λ { bound → name _ ; (free i) → wk (h i) }
    where
    wk : ∀ {a b c} → Entry t s x a b c → Entry t s (C.up x) (C.up a) (C.up b) (C.up c)
    wk (name i) = name _
    wk mark rewrite up-eval {V = W} t k-unit | up-eval t x | up-eval s x = mark

  too-early : Issued t s x σ τ ρ → (n : Nat) → near n t ≡ false →
              (y : KTm _) → changed n (subst σ y) (subst τ y) ≡ false
  too-early {t = t} {x = x} {σ = σ} {τ = τ} {ρ = ρ} h n e (k-var i)
    with σ i | τ i | ρ i | h i
  ... | _ | _ | _ | name _ = refl
  ... | _ | _ | _ | mark = miss x t n e
  too-early h zero e (k-app a b) = refl
  too-early {t = t} h (suc n) e (k-app a b) =
    cong₂ _or_ (too-early h n (less n t e) a) (too-early h n (less n t e) b)
  too-early h n e (k-sort _) = refl
  too-early h n e (k-global _) = refl
  too-early h n e (k-pi _ _) = refl
  too-early h n e (k-sigma _ _) = refl
  too-early h n e (k-lam A b) = refl
  too-early h n e (k-pair A a b) = refl
  too-early h n e (k-fst _) = refl
  too-early h n e (k-snd _) = refl
  too-early h n e k-unit = refl
  too-early h n e k-unit-ty = refl

  below : Issued t s x σ τ ρ → before n t ≡ false → (a b : KTm _) →
          changed n (subst σ (k-app a b)) (subst τ (k-app a b)) ≡ false
  below {n = zero} h e a b = refl
  below {n = suc n} h e a b = cong₂ _or_ (too-early h n e a) (too-early h n e b)

  pick : Live t → KTm V → KTm V
  pick root x = x
  pick (left p) (k-app (k-app _ a) b) = pick p a
  pick (right p) (k-app a b) = pick p b
  pick _ _ = k-unit

  finds : (p : Live t) (x : KTm V) → pick p (eval t x) ≡ x
  finds root x = refl
  finds (left p) x = finds p x
  finds (right p) x = finds p x

module Reader {t : Tree} (p : Live t) (s : Tree) where
  private
    open Threshold
    k = depth (threshold p)

    choose : Bool → KTm V → KTm V → KTm V
    choose true z _ = eval s (pick p z)
    choose false z r = r

  -- The only data are the method type and the displayed query.
  -- If the first visible difference is at the insertion threshold,
  -- recover the argument there. Otherwise descend pointwise.
  mutual
    read : KTm V → KTm V → KTm V
    read y z = choose (changed k y z) z (walk y z)

    walk : KTm V → KTm V → KTm V
    walk (k-app a b) (k-app a′ b′) = k-app (read a a′) (read b b′)
    walk (k-pi A b) (k-pi A′ b′) = k-pi (read A A′) (read b b′)
    walk (k-sigma A b) (k-sigma A′ b′) = k-sigma (read A A′) (read b b′)
    walk (k-lam A b) (k-lam A′ b′) = k-lam (read A A′) (read b b′)
    walk (k-pair A a b) (k-pair A′ a′ b′) = k-pair (read A A′) (read a a′) (read b b′)
    walk (k-fst a) (k-fst a′) = k-fst (read a a′)
    walk (k-snd a) (k-snd a′) = k-snd (read a a′)
    walk _ z = z

  private
    identical : (y : KTm V) → read y y ≡ y
    identical (k-app a b) rewrite same k (k-app a b) = cong₂ k-app (identical a) (identical b)
    identical (k-pi A b) = cong₂ k-pi (identical A) (identical b)
    identical (k-sigma A b) = cong₂ k-sigma (identical A) (identical b)
    identical (k-lam A b) = cong₂ k-lam (identical A) (identical b)
    identical (k-pair A a b) = cong₃ k-pair (identical A) (identical a) (identical b)
    identical (k-fst a) = cong k-fst (identical a)
    identical (k-snd a) = cong k-snd (identical a)
    identical (k-sort _) = refl
    identical (k-var x) = refl
    identical (k-global _) = refl
    identical k-unit = refl
    identical k-unit-ty = refl

    tagged : Same t s → (x : KTm V) →
             read (eval t k-unit) (eval t x) ≡ eval s x
    tagged eq x with changed 0 k-unit x in e
    ... | true rewrite looks x e k t | sees (threshold p) | finds p x = refl
    ... | false rewrite point? x e = trans (identical (eval t k-unit))
      (trans (compose t point k-unit)
        (trans (cong (λ b → eval b k-unit) eq) (sym (compose s point k-unit))))

    recover : Same t s → Issued t s x σ τ ρ → (b : KTm _) →
              read (subst σ b) (subst τ b) ≡ subst ρ b
    recover {x = x} {σ = σ} {τ = τ} {ρ = ρ} eq h (k-var i) with σ i | τ i | ρ i | h i
    ... | _ | _ | _ | name _ = refl
    ... | _ | _ | _ | mark = tagged eq x
    recover eq h (k-app a b) rewrite below {n = k} h (misses (threshold p)) a b =
      cong₂ k-app (recover eq h a) (recover eq h b)
    recover eq h (k-pi A b) =
      cong₂ k-pi (recover eq h A) (recover eq (up h) b)
    recover eq h (k-sigma A b) =
      cong₂ k-sigma (recover eq h A) (recover eq (up h) b)
    recover eq h (k-lam A b) =
      cong₂ k-lam (recover eq h A) (recover eq (up h) b)
    recover eq h (k-pair A a b) =
      cong₃ k-pair (recover eq h A) (recover eq h a) (recover eq h b)
    recover eq h (k-fst a) =
      cong k-fst (recover eq h a)
    recover eq h (k-snd a) =
      cong k-snd (recover eq h a)
    recover eq h (k-sort _) = refl
    recover eq h (k-global _) = refl
    recover eq h k-unit = refl
    recover eq h k-unit-ty = refl

  correct : Same t s → (b : KTm (Lift V)) (x : KTm V) →
    read (C.cut (eval t k-unit) b) (C.cut (eval t x) b) ≡ C.cut (eval s x) b
  correct h b x = recover {x = x}
    {σ = C.one (eval t k-unit)} {τ = C.one (eval t x)} {ρ = C.one (eval s x)}
    h (λ { bound → mark ; (free i) → name i }) b
