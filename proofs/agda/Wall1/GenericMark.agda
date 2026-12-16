{-# OPTIONS --safe --without-K #-}

module Wall1.GenericMark where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.GenericSubstitutionNaturality
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Wall1.ForkTree
open import Wall1.ForkSyntax using (Live; root; left; right)

-- Invert insertion of a fixed live tree in place of one marked
-- variable, including under fresh binders. No variable comparison
-- except for recognizing that one name is required.
private variable
  V : Set
  p : V
  f : V → Bool
  t : Tree
  k : Nat

_or_ : Bool → Bool → Bool
true or b = true
false or b = b

private

  hit₁ : ∀ {a} b → a ≡ true → (a or b) ≡ true
  hit₁ b refl = refl
  hit₂ : ∀ a {b} → b ≡ true → (a or b) ≡ true
  hit₂ true _ = refl
  hit₂ false h = h

-- Look only through application nodes. The first marked occurrence
-- in the inserted tree supplies a depth threshold.
near : Nat → Tree → Bool
near n hole = true
near n point = false
near zero (fork a b) = false
near (suc zero) (fork a b) = near zero b
near (suc (suc n)) (fork a b) = near n a or near (suc n) b

private
  witness : Live t → Σ Nat (λ n → near n t ≡ true)
  witness root = 0 , refl
  witness (left {s = b} d) with witness d
  ... | n , h = suc (suc n) , hit₁ (near (suc n) b) h
  witness (right {t = a} d) with witness d
  ... | zero , h = 1 , h
  ... | suc n , h = suc (suc n) , hit₂ (near n a) h

  both : ∀ a b → (a or b) ≡ false → Σ (a ≡ false) (λ _ → b ≡ false)
  both false b e = refl , e
  both true b ()

less : (n : Nat) (t : Tree) → near (suc n) t ≡ false → near n t ≡ false
less n hole ()
less n point _ = refl
less zero (fork a b) _ = refl
less (suc zero) (fork a b) h = less 0 b (snd (both (near 0 a) _ h))
less (suc (suc n)) (fork a b) h = cong₂ _or_ (less n a (fst e)) (less (suc n) b (snd e))
  where e = both (near (suc n) a) (near (suc (suc n)) b) h

before : Nat → Tree → Bool
before zero _ = false
before (suc n) a = near n a

record Threshold (t : Tree) : Set where
  constructor level
  field
    depth : Nat
    sees : near depth t ≡ true
    misses : before depth t ≡ false
open Threshold

threshold : Live t → Threshold t
threshold {t} d = find (fst (witness d)) (snd (witness d))
  where
  find : ∀ n → near n t ≡ true → Threshold t
  find zero h = level 0 h refl
  find (suc n) h with near n t in eq
  ... | true = find n eq
  ... | false = level (suc n) h eq

private
  scan : (V → Bool) → Nat → KTm V → Bool
  scan f n (k-var i) = f i
  scan f zero (k-app _ _) = false
  scan f (suc n) (k-app a b) = scan f n a or scan f n b
  scan f _ _ = false

  matches : (p : V) (f : V → Bool) → f p ≡ true →
            ∀ n t → scan f n (eval t (k-var p)) ≡ near n t
  matches p f e n hole = e
  matches p f e n point = refl
  matches p f e zero (fork a b) = refl
  matches p f e (suc zero) (fork a b) = matches p f e zero b
  matches p f e (suc (suc zero)) (fork a b) =
    cong₂ _or_ (matches p f e zero a) (matches p f e 1 b)
  matches p f e (suc (suc (suc n))) (fork a b) =
    cong₂ _or_ (matches p f e (suc n) a) (matches p f e (suc (suc n)) b)

  test : (V → Bool) → Lift V → Bool
  test f bound = false
  test f (free i) = f i

  data Entry (t : Tree) (p : V) (f : V → Bool) : V → KTm V → Set where
    marked : Entry t p f p (eval t (k-var p))
    ordinary : ∀ i → f i ≡ false → Entry t p f i (k-var i)

  record Marks (t : Tree) (p : V) (f : V → Bool) (σ : Sub V V) : Set where
    constructor marks
    field
      named : f p ≡ true
      issued : ∀ i → Entry t p f i (σ i)
  open Marks

  variable σ : Sub V V

  weaken : ∀ (p : V) t → rename free (eval t (k-var p)) ≡ eval t (k-var (free p))
  weaken p hole = refl
  weaken p point = refl
  weaken p (fork a b) = cong₂ op (weaken p a) (weaken p b)

  raised : Marks t p f σ → Marks t (free p) (test f) (lift-sub σ)
  raised {t = t} {p = p} {f = f} h = marks (named h)
    (λ { bound → ordinary bound refl ; (free x) → up (issued h x) })
    where
    up : ∀ {i a} → Entry t p f i a → Entry t (free p) (test f) (free i) (rename free a)
    up marked rewrite weaken p t = marked
    up (ordinary i e) = ordinary (free i) e

  absent : Marks t p f σ → (n : Nat) → near n t ≡ false →
           (a : KTm _) → scan f n (subst σ a) ≡ false
  absent {t = t} {p = p} {f = f} {σ = σ} h n e (k-var i) with σ i | issued h i
  ... | _ | marked = trans (matches p f (named h) n t) e
  ... | _ | ordinary _ m = m
  absent h zero e (k-app x y) = refl
  absent {t = t} h (suc n) e (k-app x y) =
    cong₂ _or_ (absent h n (less n t e) x) (absent h n (less n t e) y)
  absent h n e (k-sort _) = refl
  absent h n e (k-global _) = refl
  absent h n e (k-pi _ _) = refl
  absent h n e (k-sigma _ _) = refl
  absent h n e (k-lam A b) = refl
  absent h n e (k-pair A a b) = refl
  absent h n e (k-fst _) = refl
  absent h n e (k-snd _) = refl
  absent h n e k-unit = refl
  absent h n e k-unit-ty = refl

  below : Marks t p f σ → (a b : KTm _) → before k t ≡ false →
          scan f k (subst σ (k-app a b)) ≡ false
  below {k = zero} h a b e = refl
  below {k = suc n} h a b e = cong₂ _or_ (absent h n e a) (absent h n e b)

  choose : Bool → V → KTm V → KTm V
  choose true p x = k-var p
  choose false p x = x

  read : (V → Bool) → V → Nat → KTm V → KTm V
  read f p n (k-var i) = k-var i
  read f p n (k-app a b) = choose (scan f n (k-app a b)) p (k-app (read f p n a) (read f p n b))
  read f p n (k-sort i) = k-sort i
  read f p n (k-global i) = k-global i
  read f p n (k-pi A z) = k-pi (read f p n A) (read (test f) (free p) n z)
  read f p n (k-sigma A z) = k-sigma (read f p n A) (read (test f) (free p) n z)
  read f p n (k-lam A z) = k-lam (read f p n A) (read (test f) (free p) n z)
  read f p n (k-pair A a b) = k-pair (read f p n A) (read f p n a) (read f p n b)
  read f p n (k-fst a) = k-fst (read f p n a)
  read f p n (k-snd a) = k-snd (read f p n a)
  read f p n k-unit-ty = k-unit-ty
  read f p n k-unit = k-unit

  new : (p : V) (f : V → Bool) → f p ≡ true → (l : Threshold t) →
        read f p (depth l) (eval t (k-var p)) ≡ k-var p
  new {t = hole} p f h l = refl
  new {t = point} p f h (level _ () _)
  new {t = fork a b} p f h l rewrite matches p f h (depth l) (fork a b) | sees l = refl

  cancel : (l : Threshold t) → Marks t p f σ →
           (x : KTm _) → read f p (depth l) (subst σ x) ≡ x
  cancel {p = p} {f = f} {σ = σ} l h (k-var i) with σ i | issued h i
  ... | _ | marked = new p f (named h) l
  ... | _ | ordinary _ m = refl
  cancel l h (k-app a b) rewrite below {k = depth l} h a b (misses l) =
    cong₂ k-app (cancel l h a) (cancel l h b)
  cancel l h (k-sort i) = refl
  cancel l h (k-global i) = refl
  cancel l h (k-pi A z) = cong₂ k-pi (cancel l h A) (cancel l (raised h) z)
  cancel l h (k-sigma A z) = cong₂ k-sigma (cancel l h A) (cancel l (raised h) z)
  cancel l h (k-lam A z) = cong₂ k-lam (cancel l h A) (cancel l (raised h) z)
  cancel l h (k-pair A a b) = cong₃ k-pair (cancel l h A) (cancel l h a) (cancel l h b)
  cancel l h (k-fst a) = cong k-fst (cancel l h a)
  cancel l h (k-snd a) = cong k-snd (cancel l h a)
  cancel l h k-unit-ty = refl
  cancel l h k-unit = refl

  name : Lift V → Bool
  name bound = true
  name (free _) = false

  tag : (t : Tree) → Marks t (bound {V}) name (swap t)
  tag t = marks refl (λ { bound → marked ; (free i) → ordinary _ refl })

unpack : Live t → KTm (Lift V) → KTm (Lift V)
unpack d = read name bound (depth (threshold d))

undo : (d : Live t) (x : KTm (Lift V)) → unpack d (subst (swap t) x) ≡ x
undo {t = t} d x = cancel (threshold d) (tag t) x
