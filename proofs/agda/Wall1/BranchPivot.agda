{-# OPTIONS --safe --without-K #-}

-- A fixed direct derivation is chosen before any of its auxiliary
-- Unit-valued operations are assigned. It has a distinguished use at
-- z that survives every such assignment. Lists run newest call first.
module Wall1.BranchPivot where

open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import LawV2.SelfContainmentGenerativity using
  (cong; trans; sym; _⊎_; inl; inr; ⊥-elim)
open import Wall1.OpenNormalization
open import Wall1.DirectedEvidence using (_↝_; cast; then-do; use; at; cycle; forward)
import Wall1.OpenSection as O

private variable
  n : Nat
  a b c t : Term n
  A : Set

infixr 5 _++_
_++_ : List A → List A → List A
[] ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

assoc : (xs ys zs : List A) → (xs ++ ys) ++ zs ≡ xs ++ (ys ++ zs)
assoc [] ys zs = refl
assoc (x ∷ xs) ys zs = cong (x ∷_) (assoc xs ys zs)

len : List A → Nat
len [] = 0
len (_ ∷ xs) = suc (len xs)

lengths : (xs ys : List A) → len (xs ++ ys) ≡ len xs + len ys
lengths [] ys = refl
lengths (_ ∷ xs) ys = cong suc (lengths xs ys)

calls : {a b : Term n} → a ↝ b → List (Term n)
calls (cast e) = []
calls (use _ t) = t ∷ []
calls (then-do h k) = calls k ++ calls h

record Cut (xs : List (Term n)) : Set where
  constructor pivot
  field
    pre post : List (Term n)
    key : Term n
    literal : key ≈ z
    whole : xs ≡ post ++ (key ∷ pre)
open Cut public

private
  before : a ↝ b → b ≈ star → a ≈ star
  before h e = cycle (then-do h (cast e)) (forward _)

  peel : R a b ≈ z → Σ (a ≈ z) (λ _ → b ≈ star)
  peel {a = a} {b} h with split (nf a) (nf b) (sound h)
    where
    split : ∀ {n} (l r : Term n) → contract l r ≡ z →
      Σ (l ≡ z) (λ _ → r ≡ star)
    split l star h = h , refl
    split l z ()
    split l (R _ _) ()
    split l (ask _ _ _) ()
  ... | i , j = complete a z i , complete b star j

  one : (B : Body n) {t : Term n} → at B t ≈ z → (t ≈ z) ⊎ (at B star ≈ z)
  one first e = inl e
  one second e = inr e
  one point e = inr e
  one neutral e = inr e
  one (call i _ _) e with sound e
  ... | ()
  one (rec B C) {t} e with peel e
  ... | i , j with one B {t} i
  ...   | inl p = inl p
  ...   | inr p = inr (join (under p (before (use C t) j)) (beta z))

  prev : (h : a ↝ b) → b ≈ z → Cut (calls h) ⊎ (a ≈ z)
  prev (cast e) p = inr (join e p)
  prev (use A t) p with one A {t} p
  ... | inl u = inl (pivot [] [] t u refl)
  ... | inr r = inr r
  prev (then-do h k) p with prev k p
  ... | inl (pivot l r t q e) = inl (pivot (l ++ calls h) r t q
    (trans (cong (_++ calls h) e) (assoc r (t ∷ l) (calls h))))
  ... | inr u with prev h u
  ...   | inr v = inr v
  ...   | inl (pivot l r t q e) = inl (pivot l (calls k ++ r) t q
    (trans (cong (calls k ++_) e) (sym (assoc (calls k) r (t ∷ l)))))

required : (h : O.Open n) → Cut (calls h)
required h with prev h same
... | inl c = c
... | inr p with sound p
...   | ()

slots : a ↝ b → Nat
slots h = len (calls h)

cost : (h : O.Open n) (c : Cut (calls h)) →
  slots h ≡ len (post c) + suc (len (pre c))
cost h (pivot l r t q e) = trans (cong len e) (lengths r (t ∷ l))
