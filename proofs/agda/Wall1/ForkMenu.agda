{-# OPTIONS --safe --without-K #-}

module Wall1.ForkMenu where

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Agda.Builtin.List as L using (List)
open import LawV2.GenericSubstitutionNaturality using (cong; cong₂; trans; sym)
open import LawV2.SelfContainmentGenerativity using (Fin; Injective; _≤_; z≤n; s≤s; fzero; fsuc)
open import Wall1.ForkView
open import Wall1.ForkCost

private variable
  n k : Nat
  r : Profile
  i j : Level


Determines : Profile → Plan n → Plan n → Set
Determines r s t = ∀ (x y : Word r _) → see s x ≡ see s y → see t x ≡ see t y

small : ∀ {k} → k ≤ 1 → (a b : Fin k) → a ≡ b
small (s≤s z≤n) fzero fzero = refl
small (s≤s z≤n) fzero (fsuc ())
small (s≤s z≤n) (fsuc ()) _

necessary-cost : (s t : Plan n) → Determines r s t → cost r s t ≤ 1
necessary-cost {r = r} s t h = least s t (λ (_ : Word r _) → fzero) (λ x y p _ → h x y p)

free : (s t : Plan n) → cost r s t ≤ 1 → Determines r s t
free {r = r} s t h x y e = trans (sym (upper s t x))
  (trans (cong₂ (decode-with s t) e (small h (send s t x) (send s t y))) (upper s t y))

again : (s t : Plan n) → cost r s t ≤ 1 →
        (x : Word r n) → see t (see s x) ≡ see t x
again s t h x = free s t h _ _ (idem s x)
  where
  idem : ∀ {r n} (s : Plan n) (x : Word r n) → see s (see s x) ≡ see s x
  idem nil [] = refl
  idem (i ∷ᵖ s) (d ∷ w) = cong₂ _∷_ (each i d) (idem s w)
    where
    each : ∀ {r} (i : Level) (d : Digit r) → mask i (mask i d) ≡ mask i d
    each blind d = refl
    each full d = refl
    each split d = mask-meet split split d

-- Only the licensed plans are required. Their join is a sufficient
-- statistic even if no individual client is allowed to ask for it.
best : List (Plan n) → Plan n
best {n} L.[] = uniform blind n
best (t L.∷ ts) = joint t (best ts)

all-answers : List (Plan n) → Word r n → List (Word r n)
all-answers L.[] w = L.[]
all-answers (t L.∷ ts) w = see t w L.∷ all-answers ts w

restore : (ts : List (Plan n)) (w : Word r n) →
          all-answers ts (see (best ts) w) ≡ all-answers ts w
restore L.[] w = refl
restore (t L.∷ ts) w = cong₂ L._∷_ (joint-left t (best ts) w)
  (trans (sym (restore ts (see (joint t (best ts)) w)))
    (trans (cong (all-answers ts) (joint-right t (best ts) w)) (restore ts w)))

reflect : (ts : List (Plan n)) (x y : Word r n) →
          all-answers ts x ≡ all-answers ts y → see (best ts) x ≡ see (best ts) y
reflect L.[] [] [] p = refl
reflect L.[] (_ ∷ x) (_ ∷ y) p = cong (hold ∷_) (reflect L.[] x y refl)
reflect (t L.∷ ts) x y p = trans (sym (recover t (best ts) x))
  (trans (cong₂ (merge t (best ts)) (fst (parts p)) (reflect ts x y (snd (parts p))))
         (recover t (best ts) y))
  where
  parts : ∀ {A : Set} {a b : A} {c d} → a L.∷ c ≡ b L.∷ d → Σ (a ≡ b) (λ _ → c ≡ d)
  parts refl = refl , refl

menu-upper : (s : Plan n) (ts : List (Plan n)) (w : Word r n) →
  all-answers ts (decode-with s (best ts) (see s w) (send s (best ts) w)) ≡ all-answers ts w
menu-upper s ts w rewrite upper s (best ts) w = restore ts w

menu-lower : (s : Plan n) (ts : List (Plan n)) (f : Word r n → Fin k) →
  (∀ x y → see s x ≡ see s y → f x ≡ f y → all-answers ts x ≡ all-answers ts y) →
  cost r s (best ts) ≤ k
menu-lower s ts f h = least s (best ts) f (λ x y e p → reflect ts x y (h x y e p))
