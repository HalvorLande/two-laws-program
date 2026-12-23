{-# OPTIONS --safe --without-K #-}

-- Step 5, line by line: the logic of the lines that were loose (collab message 081).
--
--   1. A change and its exact opposite. If the full entropy stays below every
--      enclosing cut, the edge cannot lie above another cut by more than what
--      is missing at second order.
--   2. Bending a snapshot. What bending gains is at most of second order.
--   3. Walking outwards. If the value here is an average of the values one
--      step further out, up to an error, the errors only add up.
--   4. Tilting. If nothing rides along two different fronts, a value that
--      changes smoothly with the tilt is zero for every tilt.
--
-- Assumed as input: that entropies, areas and cuts obey the hypotheses.
-- Sizes are natural numbers, so the statement for the opposite sign is
-- obtained by applying the same lemma to the opposite change.
module Opus.Walk where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import LawV2.SelfContainmentGenerativity
  using (¬_; _⊎_; inl; inr; cong; sym; trans; subst; _≤_; z≤n; s≤s; ≤-refl; ≤-trans)

------------------------------------------------------------------------
-- Arithmetic

private
  +-zero : ∀ a → a + 0 ≡ a
  +-zero zero = refl
  +-zero (suc a) = cong suc (+-zero a)

  +-suc : ∀ a b → a + suc b ≡ suc (a + b)
  +-suc zero b = refl
  +-suc (suc a) b = cong suc (+-suc a b)

  +-comm : ∀ a b → a + b ≡ b + a
  +-comm zero b = sym (+-zero b)
  +-comm (suc a) b = trans (cong suc (+-comm a b)) (sym (+-suc b a))

  +-assoc : ∀ a b c → (a + b) + c ≡ a + (b + c)
  +-assoc zero b c = refl
  +-assoc (suc a) b c = cong suc (+-assoc a b c)

  -- (a + b) + (c + d) = (a + c) + (b + d)
  cross : ∀ a b c d → (a + b) + (c + d) ≡ (a + c) + (b + d)
  cross a b c d =
    trans (+-assoc a b (c + d))
      (trans (cong (a +_) (trans (sym (+-assoc b c d)) (trans (cong (_+ d) (+-comm b c)) (+-assoc c b d))))
        (sym (+-assoc a c (b + d))))

  *-zero : ∀ a → a * 0 ≡ 0
  *-zero zero = refl
  *-zero (suc a) = *-zero a

  *-+ : ∀ a b c → a * (b + c) ≡ a * b + a * c
  *-+ zero b c = refl
  *-+ (suc a) b c = trans (cong ((b + c) +_) (*-+ a b c)) (cross b c (a * b) (a * c))

  +-* : ∀ a b c → (a + b) * c ≡ a * c + b * c
  +-* zero b c = refl
  +-* (suc a) b c = trans (cong (c +_) (+-* a b c)) (sym (+-assoc c (a * c) (b * c)))

  *-comm : ∀ a b → a * b ≡ b * a
  *-comm a zero = *-zero a
  *-comm a (suc b) = trans (*-+ a 1 b) (trans (cong (_+ a * b) (one a)) (cong (a +_) (*-comm a b)))
    where
    one : ∀ a → a * 1 ≡ a
    one zero = refl
    one (suc a) = cong suc (one a)

  same : ∀ {a b} → a ≡ b → a ≤ b
  same {a} e = subst (a ≤_) e ≤-refl

  +-mono : ∀ {a b c d} → a ≤ b → c ≤ d → a + c ≤ b + d
  +-mono {b = zero} z≤n q = q
  +-mono {b = suc b} z≤n q = ≤-trans (+-mono {b = b} z≤n q) (up _)
    where
    up : ∀ n → n ≤ suc n
    up zero = z≤n
    up (suc n) = s≤s (up n)
  +-mono (s≤s p) q = s≤s (+-mono p q)

  drop : ∀ a {b c} → a + b ≤ a + c → b ≤ c
  drop zero p = p
  drop (suc a) (s≤s p) = drop a p

  either : ∀ a b → (a ≤ b) ⊎ (b ≤ a)
  either zero b = inl z≤n
  either (suc a) zero = inr z≤n
  either (suc a) (suc b) with either a b
  ... | inl p = inl (s≤s p)
  ... | inr p = inr (s≤s p)

  *-mono : ∀ k {a b} → a ≤ b → k * a ≤ k * b
  *-mono zero p = z≤n
  *-mono (suc k) p = +-mono p (*-mono k p)

  -- strictly larger stays strictly larger, so a common positive factor can go
  share : ∀ w a b → suc w * a ≤ suc w * b → a ≤ b
  share w a b p with either a b
  ... | inl q = q
  ... | inr q = drop (w * b) (≤-trans (≤-trans (same (+-comm (w * b) a)) (+-mono ≤-refl (*-mono w q))) (≤-trans p (same (+-comm b (w * b)))))

------------------------------------------------------------------------
-- 1. A change and its exact opposite

-- base       : what the edge and the other cut both cost in empty space
-- here, there : what the change adds at the edge and at the other cut
-- full⁺, full⁻ : full entropy after the change and after its opposite
-- missing    : what is lost at second order

opposites : ∀ {base here there full⁺ full⁻ missing} →
  full⁺ ≤ base + there →                 -- the other cut encloses the side
  full⁻ + here ≤ base →                  -- so does the edge, for the opposite change
  base + base ≤ (full⁺ + full⁻) + missing →  -- a true entropy, no change without opposite
  here ≤ there + missing
opposites {base} {here} {there} {full⁺} {full⁻} {missing} above edge true =
  drop (base + base) (≤-trans (+-mono true ≤-refl) (≤-trans (same shuffle) (≤-trans (+-mono (+-mono above edge) ≤-refl) (same back))))
  where
  shuffle : ((full⁺ + full⁻) + missing) + here ≡ (full⁺ + (full⁻ + here)) + missing
  shuffle = trans (+-assoc (full⁺ + full⁻) missing here)
    (trans (cong ((full⁺ + full⁻) +_) (+-comm missing here))
      (trans (sym (+-assoc (full⁺ + full⁻) here missing)) (cong (_+ missing) (+-assoc full⁺ full⁻ here))))
  back : ((base + there) + base) + missing ≡ (base + base) + (there + missing)
  back = trans (cong (_+ missing) (trans (+-assoc base there base) (trans (cong (base +_) (+-comm there base)) (sym (+-assoc base base there)))))
    (+-assoc (base + base) there missing)

------------------------------------------------------------------------
-- 2. Bending: slope s gains at most m * s and costs s * s / 2.
--    So the net gain is at most m * m / 2, which is of second order.

private
  ordered : ∀ m k → m * (m + k) + m * (m + k) ≤ m * m + (m + k) * (m + k)
  ordered m k = ≤-trans (same left) (+-mono {a = m * m} ≤-refl (≤-trans (+-mono (≤-refl {m * (m + k)}) more) (same (sym (+-* m k (m + k))))))
    where
    left : m * (m + k) + m * (m + k) ≡ m * m + (m * (m + k) + m * k)
    left = trans (cong (_+ m * (m + k)) (*-+ m m k))
      (trans (+-assoc (m * m) (m * k) (m * (m + k))) (cong (m * m +_) (+-comm (m * k) (m * (m + k)))))
    more : m * k ≤ k * (m + k)
    more = ≤-trans (same (*-comm m k)) (≤-trans (≤-trans (same (sym (+-zero (k * m)))) (+-mono ≤-refl z≤n)) (same (sym (*-+ k m k))))

  -- a ≤ b means b is a plus something
  data Rest (a : Nat) : Nat → Set where
    _,_ : ∀ {b} (k : Nat) → a + k ≡ b → Rest a b

  rest : ∀ {a b} → a ≤ b → Rest a b
  rest {b = b} z≤n = b , refl
  rest (s≤s p) with rest p
  ... | k , e = k , cong suc e

bending-gains-little : ∀ m s → m * s + m * s ≤ m * m + s * s
bending-gains-little m s with either m s
... | inl p with rest p
...   | k , refl = ordered m k
bending-gains-little m s | inr p with rest p
...   | k , refl = ≤-trans (same (trans (cong (_+ (s + k) * s) (*-comm (s + k) s)) (cong (s * (s + k) +_) (*-comm (s + k) s))))
                     (≤-trans (ordered s k) (same (+-comm (s * s) ((s + k) * (s + k)))))

------------------------------------------------------------------------
-- 3. Walking outwards

module _ (error far : Nat) where

  mutual
    -- Walk n v : the value v is reached from far away in n averages
    data Walk : Nat → Nat → Set where
      far-away : ∀ {v} → v ≤ far → Walk 0 v
      average : ∀ {n w total v} → Parts n (suc w) total →
        suc w * v ≤ total + suc w * error → Walk (suc n) v

    -- Parts n w t : values with weights that sum to w and weighted total t
    data Parts (n : Nat) : Nat → Nat → Set where
      none : Parts n 0 0
      part : ∀ {w t v} p → Walk n v → Parts n w t → Parts n (p + w) (p * v + t)

  mutual
    errors-add-up : ∀ {n v} → Walk n v → v ≤ n * error + far
    errors-add-up (far-away p) = p
    errors-add-up {suc n} {v} (average {w = w} {total = total} parts p) =
      ≤-trans (share w v ((n * error + far) + error) (≤-trans p (≤-trans (+-mono (parts-below parts) ≤-refl) (same (sym (*-+ (suc w) (n * error + far) error))))))
        (same (trans (+-comm (n * error + far) error) (sym (+-assoc error (n * error) far))))

    parts-below : ∀ {n w t} → Parts n w t → t ≤ w * (n * error + far)
    parts-below none = z≤n
    parts-below {n} (part {w = w} {v = v} p walk parts) =
      ≤-trans (+-mono (*-mono p (errors-add-up walk)) (parts-below parts)) (same (sym (+-* p w (n * error + far))))

------------------------------------------------------------------------
-- 4. Tilting

module _ {Front : Set} (Rides Left-over : Front → Set)
  (leaves : ∀ g → ¬ Rides g → ¬ Left-over g)   -- what does not ride along leaves nothing far away
  (f g h : Front)
  (never-both : Rides g → ¬ Rides h)           -- g and h are different fronts
  (smooth-g : Left-over f → Left-over g)       -- and so close to f that a left-over at f
  (smooth-h : Left-over f → Left-over h)       -- would still show at g and at h
  where

  no-exception : ¬ Left-over f
  no-exception left = leaves g (λ rides-g → leaves h (never-both rides-g) (smooth-h left)) (smooth-g left)
