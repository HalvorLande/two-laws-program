{-# OPTIONS --safe --without-K #-}

-- A later equality request may depend on all preceding answers.
-- Depth counts binary equality questions, not the sizes of their bodies.
module Wall1.AdaptiveChecks where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import LawV2.SelfContainmentGenerativity using
  (Fin; fzero; fsuc; fsuc-inj; Injective; fin-inj-le; _≤_; s≤s; inl; inr;
   ¬_; ⊥; ⊥-elim; cong; sym; trans)
open import Wall1.OpenNormalization
open import Wall1.MixedQuery using (Universal; AtMostOneLive; dichotomy)
import Wall1.DirectedEvidence as D

private
  variable
    k m : Nat
    p q : Term zero

  decide : (p q : Term zero) → D.Dec (p ≈ q)
  decide p q with D.decide p q | D.decide q p
  ... | inl h | inl j = inl (D.cycle h j)
  ... | inr no | _ = inr (λ e → no (D.cast e))
  ... | inl _ | inr no = inr (λ e → no (D.cast (back e)))

Live : Term zero → Set
Live p = ¬ (p ≈ star)

Hit : Body zero → Body zero → Term zero → Set
Hit A B p = apply A p star ≈ apply B p star

test : ∀ A B p → D.Dec (Hit A B p)
test A B p = decide (apply A p star) (apply B p star)

data Tree : Nat → Set where
  stop : Tree k
  branch : Body zero → Body zero → Tree k → Tree k → Tree (suc k)

path : Tree k → Term zero → List Bool
path stop _ = []
path (branch A B yes no) p with test A B p
... | inl _ = true ∷ path yes p
... | inr _ = false ∷ path no p

private
  yes-path : ∀ A B (s t : Tree k) p → Hit A B p →
             path (branch A B s t) p ≡ true ∷ path s p
  yes-path A B s t p h with test A B p
  ... | inl _ = refl
  ... | inr f = ⊥-elim (f h)

  no-path : ∀ A B (s t : Tree k) p → ¬ Hit A B p →
            path (branch A B s t) p ≡ false ∷ path t p
  no-path A B s t p h with test A B p
  ... | inl f = ⊥-elim (h f)
  ... | inr _ = refl

invariant : (s : Tree k) → p ≈ q → path s p ≡ path s q
invariant stop e = refl
invariant {p = p} {q = q} (branch A B s t) e with test A B p | test A B q
... | inl h | inl j = cong (true ∷_) (invariant s e)
... | inr h | inr j = cong (false ∷_) (invariant t e)
... | inl h | inr j = ⊥-elim (j (join (back (respects A e same)) (join h (respects B e same))))
... | inr h | inl j = ⊥-elim (h (join (respects A e same) (join j (back (respects B e same)))))

-- A universal question spends no new code. Otherwise the live yes
-- branch contains at most one class, so reserve one code for all of it.
record Bound (s : Tree k) : Set where
  constructor bound
  field
    code : Term zero → Fin (suc k)
    sound-code : ∀ p q → Live p → Live q → code p ≡ code q → path s p ≡ path s q
open Bound public

private
  universal : ∀ A B (s t : Tree k) → Universal A B → Bound s → Bound (branch A B s t)
  universal A B s t h l = bound (λ p → fsuc (code l p)) λ p q i j e →
    trans (yes-path A B s t p (h p))
      (trans (cong (true ∷_) (sound-code l p q i j (fsuc-inj e)))
        (sym (yes-path A B s t q (h q))))

  singleton : ∀ A B (s t : Tree k) → AtMostOneLive A B → Bound t → Bound (branch A B s t)
  singleton {k} A B s t h l = bound (λ p → mark p (test A B p))
    (λ p q i j → law p q i j (test A B p) (test A B q))
    where
    mark : ∀ p → D.Dec (Hit A B p) → Fin (suc (suc k))
    mark p (inl _) = fzero
    mark p (inr _) = fsuc (code l p)

    law : ∀ p q → Live p → Live q → ∀ (a : D.Dec (Hit A B p)) (b : D.Dec (Hit A B q)) →
          mark p a ≡ mark q b → path (branch A B s t) p ≡ path (branch A B s t) q
    law p q i j (inl a) (inl b) _ = invariant (branch A B s t) (h p q i j a b)
    law p q i j (inl _) (inr _) ()
    law p q i j (inr _) (inl _) ()
    law p q i j (inr a) (inr b) e = trans (no-path A B s t p a)
      (trans (cong (false ∷_) (sound-code l p q i j (fsuc-inj e)))
        (sym (no-path A B s t q b)))

compress : (s : Tree k) → Bound s
compress stop = bound (λ _ → fzero) (λ _ _ _ _ _ → refl)
compress (branch A B s t) with dichotomy A B
... | inl h = universal A B s t h (compress s)
... | inr h = singleton A B s t h (compress t)

Separates : Tree k → (Fin m → Term zero) → Set
Separates s f = Injective (λ i → path s (f i))

live-bound : (s : Tree k) (f : Fin m → Term zero) →
             (∀ i → Live (f i)) → Separates s f → m ≤ suc k
live-bound s f h sep = fin-inj-le (λ i → code (compress s) (f i))
  (λ {i} {j} eq → sep {i} {j}
    (sound-code (compress s) (f i) (f j) (h i) (h j) eq))

-- The point class may branch with a live solution at many nodes.
-- Isolate that class globally, paying one additional code only once.
all-code : (s : Tree k) → Term zero → Fin (suc (suc k))
all-code s p with decide p star
... | inl _ = fzero
... | inr _ = fsuc (code (compress s) p)

all-sound : (s : Tree k) → ∀ p q → all-code s p ≡ all-code s q → path s p ≡ path s q
all-sound s p q with decide p star | decide q star
... | inl h | inl j = λ _ → invariant s (join h (back j))
... | inl _ | inr _ = λ ()
... | inr _ | inl _ = λ ()
... | inr h | inr j = λ e → sound-code (compress s) p q h j (fsuc-inj e)

all-bound : (s : Tree k) (f : Fin m → Term zero) → Separates s f → m ≤ suc (suc k)
all-bound s f sep = fin-inj-le (λ i → all-code s (f i))
  (λ {i} {j} eq → sep {i} {j} (all-sound s (f i) (f j) eq))

-- Matching lower bounds. For live r the following query accepts
-- exactly the point class and the class of r. At the point the two
-- sides contract at different nodes. At live inputs both outer
-- recursors survive, and their right children disclose the answer.
lhs rhs : Term zero → Body zero
lhs r = rec (rec point first) (embed r)
rhs r = rec (rec point (embed r)) first

hit-point : ∀ r → Hit (lhs r) (rhs r) star
hit-point r = join (under (beta star) same) (back (beta _))

hit-self : ∀ r → Hit (lhs r) (rhs r) r
hit-self r = under (under same (back e)) e
  where e = identical (embedded r r star)

private
  visible : ∀ (a b : Term zero) → Live b → nf (R a b) ≡ R (nf a) (nf b)
  visible a b h with nf b in e
  ... | star = ⊥-elim (h (complete b star e))
  ... | z = refl
  ... | R _ _ = refl

  right : ∀ {a b c d : Term zero} → R a b ≡ R c d → b ≡ d
  right refl = refl

identify : ∀ r p → Live r → Live p → Hit (lhs r) (rhs r) p → r ≈ p
identify r p hr hp h = complete r p (right
  (trans (sym (visible (R star p) r hr)) (trans (sound eq) (visible (R star r) p hp))))
  where
  e = identical (embedded r p star)
  eq : R (R star p) r ≈ R (R star r) p
  eq = join (under same (back e)) (join h (under (under same e) same))

-- Run every query, irrespective of earlier replies.
suite : ∀ k → (Fin k → Term zero) → Tree k
suite zero f = stop
suite (suc k) f = branch (lhs (f fzero)) (rhs (f fzero)) rest rest
  where rest = suite k (λ i → f (fsuc i))

private
  tail : List Bool → List Bool
  tail [] = []
  tail (_ ∷ l) = l

  drop : ∀ A B (s : Tree k) p → tail (path (branch A B s s) p) ≡ path s p
  drop A B s p with test A B p
  ... | inl _ = refl
  ... | inr _ = refl

  head-hit : ∀ A B (s : Tree k) p q →
             path (branch A B s s) p ≡ path (branch A B s s) q → Hit A B p → Hit A B q
  head-hit A B s p q e h with test A B q
  ... | inl yes = yes
  ... | inr no = ⊥-elim (bad (trans (sym (yes-path A B s s p h)) e))
    where
    bad : ∀ {l m : List Bool} → true ∷ l ≡ false ∷ m → ⊥
    bad ()

  probe : ∀ k f p q → path (suite k f) p ≡ path (suite k f) q →
          (i : Fin k) → Hit (lhs (f i)) (rhs (f i)) p → Hit (lhs (f i)) (rhs (f i)) q
  probe zero _ _ _ _ ()
  probe (suc k) f p q e fzero = head-hit (lhs (f fzero)) (rhs (f fzero)) (suite k (λ j → f (fsuc j))) p q e
  probe (suc k) f p q e (fsuc i) = probe k g p q
    (trans (sym (drop L H s p)) (trans (cong tail e) (drop L H s q))) i
    where
    g = λ i → f (fsuc i)
    s = suite k g
    L = lhs (f fzero)
    H = rhs (f fzero)

Distinct : (Fin m → Term zero) → Set
Distinct f = ∀ i j → f i ≈ f j → i ≡ j

-- Test every live class except the first. That first class has
-- only negative answers. Every remaining class has a single yes.
panel : ∀ k → (Fin (suc k) → Term zero) → Tree k
panel k f = suite k (λ i → f (fsuc i))

tight-live : ∀ k (f : Fin (suc k) → Term zero) →
             (∀ i → Live (f i)) → Distinct f → Separates (panel k f) f
tight-live k f live inj = separate
  where
  recover : ∀ i j → path (panel k f) (f (fsuc i)) ≡ path (panel k f) (f j) → fsuc i ≡ j
  recover i j e = inj (fsuc i) j (identify (f (fsuc i)) (f j) (live (fsuc i)) (live j)
    (probe k (λ a → f (fsuc a)) (f (fsuc i)) (f j) e i (hit-self (f (fsuc i)))))

  separate : Separates (panel k f) f
  separate {fzero} {fzero} _ = refl
  separate {fzero} {fsuc j} e = sym (recover j fzero (sym e))
  separate {fsuc i} {j} e = recover i j e

extend : (Fin m → Term zero) → Fin (suc m) → Term zero
extend f fzero = star
extend f (fsuc i) = f i

-- The point has only positive answers. From depth two onward this
-- path differs from every path on the live family.
tight-all : ∀ k (f : Fin (suc k) → Term zero) → 2 ≤ k →
            (∀ i → Live (f i)) → Distinct f → Separates (panel k f) (extend f)
tight-all k f depth live inj = separate
  where
  none : ∀ j → path (panel k f) star ≡ path (panel k f) (f j) → ⊥
  none j e = impossible k depth (λ i → inj (fsuc i) j
    (identify (f (fsuc i)) (f j) (live (fsuc i)) (live j)
      (probe k (λ a → f (fsuc a)) star (f j) e i (hit-point (f (fsuc i))))))
    where
    impossible : ∀ n → 2 ≤ n → ∀ {j : Fin (suc n)} → (∀ i → fsuc i ≡ j) → ⊥
    impossible _ (s≤s (s≤s _)) hit with trans (hit fzero) (sym (hit (fsuc fzero)))
    ... | ()

  separate : Separates (panel k f) (extend f)
  separate {fzero} {fzero} _ = refl
  separate {fzero} {fsuc j} e = ⊥-elim (none j e)
  separate {fsuc i} {fzero} e = ⊥-elim (none i (sym e))
  separate {fsuc i} {fsuc j} e = cong fsuc (tight-live k f live inj {i} {j} e)

-- At depths zero and one the point cannot add an extra path.
small-bound : k ≤ 1 → (s : Tree k) (f : Fin m → Term zero) →
              Separates s f → m ≤ suc k
small-bound d stop f sep = fin-inj-le (λ i → fzero) (λ {i} {j} _ → sep {i} {j} refl)
small-bound {m = m} (s≤s d) (branch A B s t) f sep = one d s t sep
  where
  one : ∀ {k} → k ≤ 0 → (s t : Tree k) → Separates (branch A B s t) f → m ≤ suc (suc k)
  one {zero} _ stop stop h = fin-inj-le (λ i → bit (f i))
    (λ {i} {j} e → h {i} {j} (read-bit (f i) (f j) e))
    where
    bit : Term zero → Fin 2
    bit p with test A B p
    ... | inl _ = fzero
    ... | inr _ = fsuc fzero

    read-bit : ∀ p q → bit p ≡ bit q →
               path (branch A B stop stop) p ≡ path (branch A B stop stop) q
    read-bit p q with test A B p | test A B q
    ... | inl _ | inl _ = λ _ → refl
    ... | inr _ | inr _ = λ _ → refl
    ... | inl _ | inr _ = λ ()
    ... | inr _ | inl _ = λ ()

-- A concrete family of any requested size, using linear-size terms.
tag : Fin m → Term zero
tag fzero = z
tag (fsuc i) = R star (tag i)

private
  normal-tag : (i : Fin m) → nf (tag i) ≡ tag i
  normal-tag fzero = refl
  normal-tag (fsuc fzero) = refl
  normal-tag (fsuc (fsuc i)) rewrite normal-tag (fsuc i) = refl

  not-star : (i : Fin m) → ¬ (tag i ≡ star)
  not-star fzero ()
  not-star (fsuc i) ()

  inject-tag : (i j : Fin m) → tag i ≡ tag j → i ≡ j
  inject-tag fzero fzero _ = refl
  inject-tag fzero (fsuc _) ()
  inject-tag (fsuc _) fzero ()
  inject-tag (fsuc i) (fsuc j) e = cong fsuc (inject-tag i j (right e))

live-tag : (i : Fin m) → Live (tag i)
live-tag i e = not-star i (trans (sym (normal-tag i)) (sound e))

distinct-tag : Distinct (tag {m})
distinct-tag i j e = inject-tag i j
  (trans (sym (normal-tag i)) (trans (sound e) (normal-tag j)))

attain-live : ∀ k → Separates (panel k tag) (tag {suc k})
attain-live k = tight-live k tag live-tag distinct-tag

attain-all : ∀ k → 2 ≤ k → Separates (panel k tag) (extend (tag {suc k}))
attain-all k d = tight-all k tag d live-tag distinct-tag
