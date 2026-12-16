{-# OPTIONS --safe --without-K #-}

-- When can a single positive program specialize to the ORIGINAL
-- evidence whenever its two indices become convertible?
module Wall1.TiedEvidence where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.Sigma using (Σ; _,_; fst)
open import Agda.Builtin.Unit using (⊤; tt)
open import LawV2.SelfContainmentGenerativity using
  (fzero; ¬_; ⊥; ⊥-elim; _×_; _,_; _⊎_; inl; inr;
   _≤_; _<_; z≤n; s≤s; ≤-refl; ≤-trans; cong; sym; trans)
open import Wall1.OpenNormalization
open import Wall1.DirectedEvidence
import Wall1.ReverseOrder as O
import Wall1.TerminalEvidence as E
import Wall1.SuffixSyntax as D
import Wall1.PointSyntax as U
import Wall1.ContextualReceipt as C
module V = C.Verification

private
  variable
    x y a b : Term 1
    p q : Term zero
    n i j : Nat

-- This particular specialization preserves AND reflects computation
-- to the constructor. All selector calls become the same fresh neutral.
opaque-test : Sub 1 zero
opaque-test = images z (λ _ → neutral)

-- For a comparison of two ordered endpoints the number of occurrences
-- of the neutral in their terminal images suffices to detect equality.
weight : Term zero → Nat
weight star = zero
weight z = 1
weight (R a b) = weight a + weight b

private
  plus-zero : ∀ i → i + zero ≡ i
  plus-zero zero = refl
  plus-zero (suc i) rewrite plus-zero i = refl

  add : ∀ {i j k l} → i ≡ j → k ≡ l → i + k ≡ j + l
  add refl refl = refl

  invariant : p ≈ q → weight p ≡ weight q
  invariant (beta p) = plus-zero (weight p)
  invariant same = refl
  invariant (back h) = sym (invariant h)
  invariant (join h k) = trans (invariant h) (invariant k)
  invariant (under h k) = add (invariant h) (invariant k)

  zero-parts : ∀ i j → i + j ≡ zero → (i ≡ zero) × (j ≡ zero)
  zero-parts zero j h = refl , h
  zero-parts (suc i) j ()

  point-only : ∀ p → weight p ≡ zero → p ≈ star
  point-only star h = same
  point-only z ()
  point-only (R a b) h with zero-parts (weight a) (weight b) h
  ... | u , v = join (under (point-only a u) (point-only b v)) (beta star)

  right-le : ∀ k → i ≤ j → k + i ≤ k + j
  right-le zero h = h
  right-le (suc k) h = s≤s (right-le k h)

  sum-le : ∀ {i j k l} → i ≤ j → k ≤ l → i + k ≤ j + l
  sum-le {j = j} {k} h g = ≤-trans (O.left h k) (right-le j g)

  le : p ↝ q → weight p ≤ weight q
  le {p} {q} (cast h) rewrite invariant h = ≤-refl
  le (then-do h k) = ≤-trans (le h) (le k)
  le (use A t) = step-up A t
    where
    step-up : ∀ (A : Body zero) t → weight (at A star) ≤ weight (at A t)
    step-up first t = z≤n
    step-up second t = z≤n
    step-up point t = z≤n
    step-up neutral t = ≤-refl
    step-up (rec B C) t = sum-le (step-up B t) (step-up C t)

  add-equal : ∀ {i j k l} → i ≤ j → k ≤ l → j + l ≡ i + k → (i ≡ j) × (k ≡ l)
  add-equal {zero} {zero} h g eq = refl , sym eq
  add-equal {zero} {suc j} {k} {l} h g eq = ⊥-elim (O.absurd (bad eq))
    where
    bad : suc (j + l) ≡ k → k < k
    bad h = subst′ h (s≤s (≤-trans g (O.pad j l)))
      where
      subst′ : ∀ {u v w} → v ≡ w → u ≤ v → u ≤ w
      subst′ refl r = r
  add-equal (s≤s h) g eq with add-equal h g (pred eq)
    where
    pred : ∀ {a b} → suc a ≡ suc b → a ≡ b
    pred refl = refl
  ... | u , v = cong suc u , v

inspect : ∀ p → (p ≈ star) ⊎ ¬ (p ≈ star)
inspect p with weight p in eq
... | zero = inl (point-only p eq)
... | suc j = inr (λ h → bad (trans (sym eq) (invariant h)))
  where
  bad : suc j ≡ zero → ⊥
  bad ()

-- A test with a fresh mark and S(*,*) nonpoint reflects the point.
trial : Body zero → Sub 1 zero
trial t = images z (λ _ → t)

Live : Body zero → Set
Live A = ¬ (apply A star star ≈ star)

module LiveTest (A : Body zero) (ok : Live A) where
  σ = trial A

  private
    initial : ∀ (B : Body zero) a b → apply B star star ↝ apply B a b
    initial first a b = forward a
    initial second a b = forward b
    initial point a b = cast same
    initial neutral a b = cast same
    initial (rec B C) a b = map-R (initial B a b) (initial C a b)

  reflects : ∀ x → weight (sub σ x) ≡ zero → x ≈ star
  reflects star eq = same
  reflects z ()
  reflects (R a b) eq with zero-parts (weight (sub σ a)) (weight (sub σ b)) eq
  ... | l , r = join (under (reflects a l) (reflects b r)) (beta star)
  reflects (ask fzero a b) eq = ⊥-elim (ok
    (cycle (then-do (initial A (sub σ a) (sub σ b)) (cast (point-only _ eq)))
           (forward _)))

  point-reflects : ∀ x → sub σ x ≈ star → x ≈ star
  point-reflects x e = reflects x (invariant e)

  -- If the larger and smaller trees have equal weight here, forgetting
  -- only the selector arguments must also make their indices agree.
  equal-at : x ⊑ y → weight (sub σ x) ≡ weight (sub σ y) →
             sub opaque-test x ≈ sub opaque-test y
  equal-at {y = y} bottom h = back (along opaque-test (reflects y (sym h)))
  equal-at mark h = same
  equal-at (pair fzero _ _) h = same
  equal-at (keep l r) h with add-equal (le (reindex σ (compile l)))
                                          (le (reindex σ (compile r))) (sym h)
  ... | u , v = under (equal-at l u) (equal-at r v)
  equal-at {x = x} (skip {x = y} {t} l) h
    with add-equal (le (reindex σ (compile l))) (z≤n {weight (sub σ t)})
           (trans (sym h) (sym (plus-zero (weight (sub σ x)))))
  ... | u , v = join (back (beta _))
                     (under (equal-at l u) (back (along opaque-test (reflects t (sym v)))))

  tied : x ↝ y → sub σ x ≈ sub σ y → sub opaque-test x ≈ sub opaque-test y
  tied {x} {y} h eq = join (along opaque-test (reduces x))
    (join (equal-at (prune h) (invariant
      (join (back (along σ (reduces x))) (join eq (along σ (reduces y))))))
      (back (along opaque-test (reduces y))))

-- Record only the scrutinees. This auxiliary tree reduces to the point
-- exactly when every call disappears, even if some motives ignore it.
trace : ∀ {j} {u v : Term j} → u ↝ v → Term j
trace (cast h) = star
trace (use A t) = t
trace (then-do h g) = R (trace h) (trace g)

private
  changed : ∀ {j} {u v t w : Term j} (e : u ≡ t) (f : v ≡ w) (h : u ↝ v) →
            trace (change e f h) ≡ trace h
  changed refl refl h = refl

map-trace : ∀ {j k} {u v : Term j} (σ : Sub j k) (h : u ↝ v) →
            trace (reindex σ h) ≡ sub σ (trace h)
map-trace σ (cast h) = refl
map-trace σ (use A t) = changed (sym (applied σ A star star)) (sym (applied σ A t star))
                               (use (replace σ A) (sub σ t))
map-trace σ (then-do h g) rewrite map-trace σ h | map-trace σ g = refl

silent : ∀ {j} {u v : Term j} (h : u ↝ v) → trace h ≈ star → u ≈ v
silent (cast h) _ = h
silent (use A t) eq = respects A (back eq) same
silent (then-do h g) eq with parts (trace h) (trace g) eq
  where
  parts : ∀ {j} (a b : Term j) → R a b ≈ star → (a ≈ star) × (b ≈ star)
  parts a b eq with split (nf a) (nf b) (sound eq)
    where
    split : ∀ {j} (a b : Term j) → contract a b ≡ star → (a ≡ star) × (b ≡ star)
    split a star h = h , refl
    split a z ()
    split a (R _ _) ()
    split a (ask _ _ _) ()
  ... | l , r = complete a star l , complete b star r
... | l , r = join (silent h l) (silent g r)

-- Verify the trace test against actual terminal evidence terms.
private
  forget : D.Expr ⊤ ⊤ → Term zero
  forget e = E.term (D.forget (λ _ → U.pt) e)

  module Count (δ : ⊤ → U.Tm ⊤) where
    open E.From δ
    cost : ∀ (h : p ↝ q) (w : Out p) →
      weight (forget (fst (extend h w))) ≡ weight (forget (fst w)) + weight (trace h)
    cost (cast e) (v , c) = sym (plus-zero _)
    cost (use A t) (v , c) rewrite E.back-index t = refl
    cost (then-do h g) w rewrite cost g (extend h w) | cost h w =
      assoc (weight (forget (fst w))) (weight (trace h)) (weight (trace g))
      where
      assoc : ∀ a b c → (a + b) + c ≡ a + (b + c)
      assoc zero b c = refl
      assoc (suc a) b c = cong suc (assoc a b c)

    reduces-to : ∀ (h : p ↝ q) (w : Out p) → weight (trace h) ≡ zero →
                 fst (extend h w) D.≃ fst w
    reduces-to (cast e) (v , c) u = D.rid
    reduces-to (use A t) (v , c) u =
      D.via (D.inside U.same D.rid (E.preserve (point-only t u))) D.compute
    reduces-to (then-do h g) w u with zero-parts (weight (trace h)) (weight (trace g)) u
    ... | l , r = D.via (reduces-to g (extend h w) r) (reduces-to h w l)

Keeps : p ↝ q → Set
Keeps h = fst (E.build h) D.≃ D.arg tt

keeps : (h : p ↝ q) → trace h ≈ star → Keeps h
keeps {p} h u = Count.reduces-to (λ _ → E.index p) h (D.arg tt , D.input tt) (invariant u)

vanishes : (h : p ↝ q) → Keeps h → trace h ≈ star
vanishes {p} h e = point-only (trace h) (trans (sym (Count.cost (λ _ → E.index p) h
   (D.arg tt , D.input tt))) (invariant (E.reflect (D.forget-eq (λ _ → U.pt) e))))

-- At a tie one may not replace the witness by another term.
OnTies : x ↝ y → Set
OnTies {x} {y} h = ∀ (σ : Sub 1 zero) → sub σ x ≈ sub σ y → Keeps (reindex σ h)

-- At the constant-fresh test, every nontrivial call remains visible.
-- Thus an identity at this ONE tie forces open equality.
necessary-tie : (h : x ↝ y) → OnTies h →
                sub opaque-test x ≈ sub opaque-test y → x ≈ y
necessary-tie h law e = silent h (LiveTest.reflects neutral live (trace h)
  (invariant (join (back (identical (map-trace opaque-test h)))
                   (vanishes (reindex opaque-test h) (law opaque-test e)))))
  where
  live : Live neutral
  live a with sound a
  ... | ()

private
  twice : ∀ x → sub V.forget (sub V.forget x) ≡ sub V.forget x
  twice star = refl
  twice z = refl
  twice (R a b) rewrite twice a | twice b = refl
  twice (ask fzero a b) rewrite twice a | twice b = refl

  reset : ∀ σ x → sub (trial (body σ fzero)) (sub V.forget x) ≡ sub σ (sub V.forget x)
  reset σ star = refl
  reset σ z = refl
  reset σ (R a b) rewrite reset σ a | reset σ b = refl
  reset σ (ask fzero a b) rewrite reset σ a | reset σ b = refl

  collapse : (σ : Sub 1 zero) → apply (body σ fzero) star star ≈ star →
             ∀ x → sub σ (sub V.forget x) ≈ star
  collapse σ h star = same
  collapse σ h z = same
  collapse σ h (R a b) = join (under (collapse σ h a) (collapse σ h b)) (beta star)
  collapse σ h (ask fzero a b) = join
    (respects (body σ fzero) (collapse σ h a) (collapse σ h b)) h

Move : Term 1 → Term 1 → Set
Move x y = sub V.forget x ↝ sub V.forget y

Service : Term 1 → Term 1 → Set
Service x y = Σ (Move x y) OnTies

-- For an already possible open move, a single fixed comparison is the
-- entire extra condition for keeping the witness on EVERY later tie.
Test : Term 1 → Term 1 → Set
Test x y = sub opaque-test (sub V.forget x) ≈ sub opaque-test (sub V.forget y) →
           sub V.forget x ≈ sub V.forget y

only : ∀ x y → Service x y → Test x y
only x y (h , law) = necessary-tie h law

-- Erase the ambient mark from the program as well as the endpoints.
-- In particular, no hidden scrutinee can continue mentioning it.
clean : ∀ x y → Move x y → Move x y
clean x y h = change (twice x) (twice y) (reindex V.forget h)

enough : ∀ x y → Move x y → Test x y → Service x y
enough x y h check with decide-tie (sub opaque-test (sub V.forget x))
                                  (sub opaque-test (sub V.forget y))
  where
  decide-tie : (p q : Term zero) → Dec (p ≈ q)
  decide-tie p q with decide p q | decide q p
  ... | inl f | inl g = inl (cycle f g)
  ... | inr no | _ = inr (λ e → no (cast e))
  ... | _ | inr no = inr (λ e → no (cast (back e)))
... | inl e = cast (check e) , (λ σ _ → D.rid)
... | inr no = clean x y h , law
  where
  eq : trace (clean x y h) ≡ sub V.forget (trace h)
  eq = trans (changed (twice x) (twice y) (reindex V.forget h)) (map-trace V.forget h)
  law : OnTies (clean x y h)
  law σ tie with inspect (apply (body σ fzero) star star)
  ... | inl gone = keeps (reindex σ (clean x y h))
      (join (identical (trans (map-trace σ (clean x y h)) (cong (sub σ) eq)))
            (collapse σ gone (trace h)))
  ... | inr live = ⊥-elim (no (LiveTest.tied (body σ fzero) live h
    (join (identical (reset σ x)) (join tie (back (identical (reset σ y)))))))

-- u=S(*,*) and v=S(u,u) have solutions everywhere. A constant
-- operation hides the change of argument without hiding its use.
u v : Term 1
u = ask fzero star star
v = ask fzero u u

possible : Move u v
possible = map-S fzero (forward u) (forward u)

impossible : ¬ Service u v
impossible service with sound (only u v service same)
... | ()

-- At each terminal test taken separately, one CAN choose an identity
-- on ties. This loses uniformity before the operation is supplied.
pointwise : ∀ (σ : Sub 1 zero) →
  Σ (sub σ u ↝ sub σ v) λ h → (sub σ u ≈ sub σ v → Keeps h)
pointwise σ with decide (sub σ v) (sub σ u)
... | inl k = cast (cycle (reindex σ possible) k) , (λ _ → D.rid)
... | inr no = reindex σ possible , (λ e → ⊥-elim (no (cast (back e))))
