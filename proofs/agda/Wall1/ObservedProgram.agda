{-# OPTIONS --safe --without-K #-}

-- What survives in the actual Unit reply of one open program as the
-- later constant selector varies? The old mark is already gone.
module Wall1.ObservedProgram where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Sigma using (Σ; _,_; fst)
open import Agda.Builtin.Unit using (tt)
open import LawV2.SelfContainmentGenerativity using
  (Fin; fzero; fsuc; Injective; fin-inj-le; ¬_; ⊥; ⊥-elim; cong; trans; sym; inl; inr)
open import Wall1.OpenNormalization hiding (necessary; sufficient)
open import Wall1.DirectedEvidence
open import Wall1.TerminalRecovery
open import Wall1.PointObservation using (reply; observe; necessary; write; move)
import Wall1.SuffixSyntax as D
import Wall1.TerminalEvidence as E
import Wall1.TiedEvidence as T
import Wall1.ReverseOrder as O

private
  variable
    i j : Nat
    a b : Term i
    x y : Term 1
    p q : U

-- Actual specialization of a proof to constant Unit, with arbitrary
-- evidence input. This retains the nesting order of the calls.
run : ∀ {i} {a b : Term i} → a ↝ b → Term i → Term i
run (cast _) d = d
run (use _ t) d = R d t
run (then-do g h) d = run h (run g d)

private
  changed : ∀ {u v a b : Term i} (e : u ≡ a) (f : v ≡ b) (h : u ↝ v) d →
            run (change e f h) d ≡ run h d
  changed refl refl h d = refl

naturality : (σ : Sub i j) {a b : Term i} (h : a ↝ b) (d : Term i) →
             run (reindex σ h) (sub σ d) ≡ sub σ (run h d)
naturality σ (cast _) d = refl
naturality σ (use A t) d = changed (sym (applied σ A star star))
  (sym (applied σ A t star)) (use (replace σ A) (sub σ t)) (sub σ d)
naturality σ (then-do g h) d rewrite naturality σ g d | naturality σ h (run g d) = refl

-- Agreement with the independent evidence syntax, including composition.
private
  module From (r : U) where
    open E.From (λ _ → E.index r)
    check : (h : p ↝ q) (w : Out p) →
            observe (fst (extend h w)) ≡ run h (observe (fst w))
    check (cast _) (e , c) = refl
    check (use A t) (e , c) rewrite E.back-index t = refl
    check (then-do g h) w rewrite check h (extend g w) | check g w = refl

actual : (h : p ↝ q) → reply h ≡ run h star
actual {p} h = From.check p h (D.arg tt , D.input tt)

-- A constant terminal request, followed by a change of the one
-- remaining name. This makes sense even if the program kept that name.
special : U → Sub 1 zero
special t = compose T.opaque-test (images t (λ ()))

image-of : ∀ t x → sub (special t) x ≡ sub T.opaque-test x [ t ]
image-of t x = sym (composes T.opaque-test (images t (λ ())) x)

tie : sub T.opaque-test x ≈ sub T.opaque-test y →
      ∀ t → sub (special t) x ≈ sub (special t) y
tie {x} {y} e t = join (identical (image-of t x))
  (join (congruent e t) (back (identical (image-of t y))))

pattern-of : x ↝ y → U
pattern-of h = reply (reindex T.opaque-test h)

response : x ↝ y → U → U
response h t = reply (reindex (special t) h)

instantiate : (h : x ↝ y) → ∀ t → response h t ≡ pattern-of h [ t ]
instantiate h t = trans (actual (reindex (special t) h))
  (trans (naturality (special t) h star)
   (trans (image-of t (run h star))
    (cong (λ p → p [ t ]) (sym (trans (actual (reindex T.opaque-test h))
                                      (naturality T.opaque-test h star))))))

module Strict {x y : Term 1} (h : x ↝ y) (diff : ¬ (x ≈ y)) where
  active : ¬ (pattern-of h ≈ star)
  active e = diff (necessary h (write e))

  decode-reply : ∀ t u → u ≈ response h t → decode (pattern-of h) u ≈ t
  decode-reply t u e = recover (pattern-of h) active t u (join e (identical (instantiate h t)))

  reflects : ∀ s t → response h s ≈ response h t → s ≈ t
  reflects s t e = join (back (decode-reply s _ same)) (decode-reply t _ e)

  -- A further one-variable Unit observation either ignores the result
  -- entirely or retains every distinction. R(-,*) is an old example.
  observed : ∀ c → ¬ (c ≈ star) → ∀ s t →
    c [ response h s ] ≈ c [ response h t ] → s ≈ t
  observed c u s t e = reflects s t (cancel c u _ _ e)

  -- A view is adequate precisely if the selector parameter can be
  -- recovered on the actual histories. The reader is external.
  module View {B : Set} (save : U → B) where
    Serves Recovers : Set
    Serves = Σ (B → U) λ f → ∀ t → f (save t) ≈ response h t
    Recovers = Σ (B → U) λ f → ∀ t → f (save t) ≈ t

    need : Serves → Recovers
    need (f , ok) = (λ v → decode (pattern-of h) (f v)) , (λ t → decode-reply t _ (ok t))

    enough : Recovers → Serves
    enough (f , ok) = (λ v → pattern-of h [ f v ]) ,
      (λ t → join (plug (pattern-of h) (ok t)) (back (identical (instantiate h t))))

    distinguish : Serves → ∀ s t → save s ≡ save t → s ≈ t
    distinguish ok s t e with need ok
    ... | g , reads = join (back (reads s)) (join (identical (cong g e)) (reads t))

-- A finite menu of replies to a single reduced query would also have
-- to cover this tower in the SAME one-variable context.
tower : Nat → U
tower zero = z
tower (suc i) = R star (tower i)

private
  len : U → Nat
  len star = 0
  len z = 0
  len (R _ b) = suc (len b)

  normal : ∀ i → nf (tower i) ≡ tower i
  normal zero = refl
  normal (suc zero) = refl
  normal (suc (suc i)) rewrite normal (suc i) = refl

  length : ∀ i → len (tower i) ≡ i
  length zero = refl
  length (suc i) rewrite length i = refl

  num : Fin i → Nat
  num fzero = 0
  num (fsuc j) = suc (num j)

  inject : ∀ {k} → Injective (num {k})
  inject {x = fzero} {fzero} e = refl
  inject {x = fsuc i} {fsuc j} e = cong fsuc (inject (pred e))
    where
    pred : ∀ {a b} → suc a ≡ suc b → a ≡ b
    pred refl = refl

distinct : ∀ i j → tower i ≈ tower j → i ≡ j
distinct i j h = trans (sym (length i)) (trans (cong len
  (trans (sym (normal i)) (trans (sound h) (normal j)))) (length j))

Menu : (h : x ↝ y) → Nat → Set
Menu h k = Σ (Fin k → U) λ list → ∀ t → Σ (Fin k) λ i → list i ≈ response h t

bounded : (h : x ↝ y) → ∀ k → Menu h k → pattern-of h ≈ star
bounded h k (list , cover) with T.inspect (pattern-of h)
... | inl e = e
... | inr active = ⊥-elim (O.absurd (fin-inj-le pick apart))
  where
  pick : Fin (suc k) → Fin k
  pick i = fst (cover (tower (num i)))
  at′ : ∀ i → list (pick i) ≈ pattern-of h [ tower (num i) ]
  at′ i with cover (tower (num i))
  ... | j , e = join e (identical (instantiate h (tower (num i))))
  apart : Injective pick
  apart {i} {j} e = inject (distinct (num i) (num j)
    (cancel (pattern-of h) active _ _ (join (back (at′ i))
      (join (identical (cong list e)) (at′ j)))))

singleton : (h : x ↝ y) → pattern-of h ≈ star → Menu h 1
singleton h e = (λ _ → star) ,
  (λ t → fzero , back (join (identical (instantiate h t)) (congruent e t)))

-- This hypothesis asks only for finite ambiguity on that single
-- reduced Unit question. It never specifies the answer to be returned.
finite-at-tie : (h : x ↝ y) → ∀ k → Menu h k → x ≈ y
finite-at-tie h k m = necessary h (write (bounded h k m))
