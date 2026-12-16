{-# OPTIONS --safe --without-K #-}

-- External observation cost. A test supplies all n arguments from
-- the closed (relative to P,v,w) fragment. Its sole observation is
-- the constructor-conversion class of the resulting answer, using
-- v,w as two independent labels. No public type of booleans is used.
module Wall1.ReadoutRankTests where

open import Wall1.ReturnSyntax
open import Wall1.ReadoutRank
open import Wall1.ReadoutRankCut
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (_+_)
open import LawV2.SelfContainmentGenerativity using
  (Fin; fzero; fsuc; fzero≠fsuc; fsuc-inj; fin-inj-le; _≤_; s≤s; _⊎_; inl; inr;
   ¬_; ⊥; ⊥-elim; Injective; cong; trans; sym; subst)
open import LawV2.WeakeningMarginalProvenance using
  (fin-sum-to; fin-sum-from; fin-sum-from-to; fin-sum-to-from; +-comm)
open import Wall1.BitRequests using (power) public

private variable
  n m k : Nat
  p : Policy

Bit = Code 0
lo hi : Bit
lo = fzero
hi = fsuc fzero

Word : Nat → Set
Word k = Fin k → Bit

private
  tag : Bit → Fin n → Fin n ⊎ Fin n
  tag fzero = inl
  tag (fsuc fzero) = inr

  rest : Word (suc k) → Word k
  rest f i = f (fsuc i)

  cons : Bit → Word k → Word (suc k)
  cons b f fzero = b
  cons b f (fsuc i) = f i

  pack : Word k → Fin (power k)
  pack {zero} _ = fzero
  pack {suc k} f = fin-sum-to (tag (f fzero) (pack (rest f)))

  unpack : ∀ k → Fin (power k) → Word k
  unpack zero _ ()
  unpack (suc k) a with fin-sum-from {power k} {power k} a
  ... | inl l = cons lo (unpack k l)
  ... | inr r = cons hi (unpack k r)

  reverse : ∀ k a → pack (unpack k a) ≡ a
  reverse zero fzero = refl
  reverse (suc k) a with fin-sum-from {power k} {power k} a |
                          fin-sum-to-from {power k} {power k} a
  ... | inl l | p rewrite reverse k l = p
  ... | inr r | p rewrite reverse k r = p

  recover : (f : Word k) → ∀ i → unpack k (pack f) i ≡ f i
  recover {suc k} f i rewrite fin-sum-from-to (tag (f fzero) (pack (rest f)))
    with f fzero in p | i
  ... | fzero | fzero = sym p
  ... | fsuc fzero | fzero = sym p
  ... | fzero | fsuc j = recover (rest f) j
  ... | fsuc fzero | fsuc j = recover (rest f) j

  respects : ∀ (f g : Word k) → (∀ i → f i ≡ g i) → pack f ≡ pack g
  respects {zero} f g h = refl
  respects {suc k} f g h rewrite h fzero | respects (rest f) (rest g) (λ i → h (fsuc i)) = refl

  reflect : ∀ k a b → (∀ i → unpack k a i ≡ unpack k b i) → a ≡ b
  reflect k a b h = trans (sym (reverse k a))
    (trans (respects (unpack k a) (unpack k b) h) (reverse k b))

-- A variable-depth protocol can be padded after stopping. It can
-- select the entire next tuple on the basis of all previous answers.
data Tree (p : Policy) (n : Nat) : Nat → Set where
  done : Tree p n zero
  more : Vector p n zero → (Bit → Tree p n k) → Tree p n (suc k)

answers : Tree p n k → Term p n → Word k
answers done t ()
answers (more σ next) t = cons (rank (compose σ t)) (answers (next (rank (compose σ t))) t)

Separates : Tree p n k → Set
Separates q = ∀ t u → (∀ i → answers q t i ≡ answers q u i) → raw t ≈ raw u

lower : ∀ (q : Tree p n k) → Separates q → n + 2 ≤ power k
lower {k = k} q h = minimum (λ t → pack (answers q t)) λ t u e →
  h t u (λ i → trans (sym (recover (answers q t) i))
    (trans (cong (λ a → unpack k a i) e) (recover (answers q u) i)))

-- Reserve the all-lo word for v and the all-hi word for w. A pair
-- of transpositions pins these codes in any injection fitting the bound.
private
  widen : n ≤ m → Fin n → Fin m
  widen (s≤s h) fzero = fzero
  widen (s≤s h) (fsuc x) = fsuc (widen h x)

  widen-inj : ∀ {n m} (h : n ≤ m) → Injective (widen h)
  widen-inj (s≤s h) {fzero} {fzero} e = refl
  widen-inj (s≤s h) {fzero} {fsuc _} ()
  widen-inj (s≤s h) {fsuc _} {fzero} ()
  widen-inj (s≤s h) {fsuc x} {fsuc y} e = cong fsuc (widen-inj h {x} {y} (fsuc-inj e))

  decide : ∀ (i j : Fin n) → (i ≡ j) ⊎ ¬ (i ≡ j)
  decide fzero fzero = inl refl
  decide fzero (fsuc i) = inr (λ ())
  decide (fsuc i) fzero = inr (λ ())
  decide (fsuc i) (fsuc j) with decide i j
  ... | inl e = inl (cong fsuc e)
  ... | inr f = inr (λ e → f (fsuc-inj e))

  swap : Fin n → Fin n → Fin n → Fin n
  swap a b i with decide i a | decide i b
  ... | inl _ | _ = b
  ... | inr _ | inl _ = a
  ... | inr _ | inr _ = i

  moves : ∀ (a b : Fin n) → swap a b a ≡ b
  moves a b with decide a a
  ... | inl _ = refl
  ... | inr no = ⊥-elim (no refl)

  back-move : ∀ (a b : Fin n) → swap a b b ≡ a
  back-move a b with decide b a | decide b b
  ... | inl e | _ = e
  ... | inr _ | inl _ = refl
  ... | inr _ | inr no = ⊥-elim (no refl)

  stays : ∀ (a b i : Fin n) → ¬ (i ≡ a) → ¬ (i ≡ b) → swap a b i ≡ i
  stays a b i l r with decide i a | decide i b
  ... | inl e | _ = ⊥-elim (l e)
  ... | inr _ | inl e = ⊥-elim (r e)
  ... | inr _ | inr _ = refl

  twice : ∀ (a b i : Fin n) → swap a b (swap a b i) ≡ i
  twice a b i with decide i a | decide i b
  ... | inl refl | _ = back-move i b
  ... | inr _ | inl refl = moves a i
  ... | inr l | inr r = stays a b i l r

  swap-inj : ∀ (a b : Fin n) → Injective (swap a b)
  swap-inj a b {i} {j} h = trans (sym (twice a b i)) (trans (cong (swap a b) h) (twice a b j))

  positive : 2 + n ≤ power k → Fin k
  positive {k = zero} (s≤s ())
  positive {k = suc k} _ = fzero

module Fixed (p : Policy) (n k : Nat) (bound : n + 2 ≤ power k) where
  private
    fits : 2 + n ≤ power k
    fits = subst (λ m → m ≤ power k) (+-comm n 2) bound

    L H : Fin (power k)
    L = pack {k} (λ _ → lo)
    H = pack {k} (λ _ → hi)

    apart : ¬ (L ≡ H)
    apart e = fzero≠fsuc (trans (sym (recover {k} (λ _ → lo) (positive {k = k} fits)))
      (trans (cong (λ d → unpack k d (positive {k = k} fits)) e)
        (recover {k} (λ _ → hi) (positive {k = k} fits))))

    a b : Code n
    a = fzero
    b = fsuc fzero

    g : Code n → Fin (power k)
    g i = swap (widen fits a) L (widen fits i)

    g-inj : Injective g
    g-inj {x} {y} e = widen-inj fits {x} {y}
      (swap-inj (widen fits a) L {widen fits x} {widen fits y} e)

    ga : g a ≡ L
    ga = moves (widen fits a) L

    label : Code n → Fin (power k)
    label i = swap (g b) H (g i)

    label-inj : Injective label
    label-inj {x} {y} e = g-inj {x} {y} (swap-inj (g b) H {g x} {g y} e)

    low : label a ≡ L
    low = trans (stays (g b) H (g a) (λ e → fzero≠fsuc (g-inj {a} {b} e))
      (λ e → apart (trans (sym ga) e))) ga

    high : label b ≡ H
    high = moves (g b) H

  -- Test i replaces each local j by v or w according to bit i
  -- of its assigned label. No earlier answer affects the test.
  row : Fin k → Vector p n zero
  row i j = decode (unpack k (label (fsuc (fsuc j))) i)

  private
    entry : ∀ i c → bind (codes (row i)) c ≡ unpack k (label c) i
    entry i fzero rewrite low = sym (recover {k} (λ _ → lo) i)
    entry i (fsuc fzero) rewrite high = sym (recover {k} (λ _ → hi) i)
    entry i (fsuc (fsuc j)) = onto p (unpack k (label (fsuc (fsuc j))) i)

    bit : ∀ t i → rank (compose (row i) t) ≡ unpack k (label (rank t)) i
    bit t i = trans (evaluate (row i) t) (entry i (rank t))

  reflects : ∀ t u → (∀ i → raw (compose (row i) t) ≈ raw (compose (row i) u)) →
             raw t ≈ raw u
  reflects t u h = exact t u (label-inj {rank t} {rank u} (reflect k _ _ λ i →
    trans (sym (bit t i)) (trans (sound (compose (row i) t) (compose (row i) u) (h i))
      (bit u i))))

  private
    adapt : ∀ {j} → (Fin j → Vector p n zero) → Tree p n j
    adapt {zero} q = done
    adapt {suc j} q = more (q fzero) (λ _ → adapt (λ i → q (fsuc i)))

    reads : ∀ {j} (q : Fin j → Vector p n zero) t i →
            answers (adapt q) t i ≡ rank (compose (q i) t)
    reads {suc j} q t fzero = refl
    reads {suc j} q t (fsuc i) = reads (λ l → q (fsuc l)) t i

  tests : Tree p n k
  tests = adapt row

  upper : Separates tests
  upper t u e = reflects t u (λ i → exact (compose (row i) t) (compose (row i) u)
    (trans (sym (reads row t i)) (trans (e i) (reads row u i))))
