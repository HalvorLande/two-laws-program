{-# OPTIONS --safe --without-K #-}

module RecordGeometry.InternalLine where

-- Price the mandatory replay in Wall1.FlatHistory when the writer
-- is advancing down a line. Positions in the proof are one-based.
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import LawV2.SelfContainmentGenerativity
  using (⊥; _≤_; z≤n; s≤s; ≤-refl; Fin; Injective
        ; fin-inj-le; sym; cong; trans)
open import Wall1.FlatHistory
open import Wall1.FlatCapacity using (power)

-- The epoch starts at a full cursor. Every legal next choice, even
-- one made adaptively, must announce the next old bit on the sweep.
data Report : State → Word → Set where
  done : ∀ {s} → Report s []
  tell : ∀ {s w} (a : Seal) → Allowed s a →
         Report (push s (fresh a)) w → Report s (audit a ∷ w)

sweep : ∀ {h c w} → Report (state h c) w → size w ≡ size c → w ≡ c
sweep {c = []} done _ = refl
sweep {c = b ∷ c} (tell a ok rest) n =
  trans (cong (_∷ _) (cong audit ok)) (cong (b ∷_) (sweep rest (cancel n)))
  where
  cancel : ∀ {i j} → suc i ≡ suc j → i ≡ j
  cancel refl = refl

full : ∀ {h w} → Report (state h h) w → size w ≡ size h → w ≡ h
full = sweep

-- A cut must convey every independently variable bit that can
-- later be read on the far side. The transcript includes timing,
-- pre-positioned data, feedback and any other source-dependent help.
private
  absurd : ∀ {A : Set} → ⊥ → A
  absurd ()

  shift : ∀ u v → u + suc v ≡ suc (u + v)
  shift zero v = refl
  shift (suc u) v = cong suc (shift u v)

  move : ∀ {a b c d} → a ≡ c → b ≡ d → a ≤ b → c ≤ d
  move refl refl t = t

  half : ∀ x y → x + x ≤ y + y → x ≤ y
  half zero y t = z≤n
  half (suc x) zero ()
  half (suc x) (suc y) (s≤s t) with move (shift x x) (shift y y) t
  ... | s≤s q = s≤s (half x y q)

  positive : ∀ n → 1 ≤ power n
  positive zero = s≤s z≤n
  positive (suc n) with power n | positive n
  ... | suc k | p = s≤s z≤n

-- An m-bit record has 2^m possible values, with no constraint on
-- nonlinear coding. Distinct reports must be reconstructed exactly.
cut : ∀ m b (save : Fin (power m) → Fin (power b))
            (read : Fin (power b) → Fin (power m)) →
      (∀ x → read (save x) ≡ x) → m ≤ b
cut m b save read dec = reflect m b (fin-inj-le save one)
  where
  one : Injective save
  one {x} {y} e = trans (sym (dec x)) (trans (cong read e) (dec y))

  reflect : ∀ i j → power i ≤ power j → i ≤ j
  reflect zero j p = z≤n
  reflect (suc i) zero p with power i | positive i
  ... | suc zero | _ = absurd (bad p)
    where
    bad : 2 ≤ 1 → ⊥
    bad (s≤s ())
  ... | suc (suc _) | _ with p
  ...   | s≤s ()
  reflect (suc i) (suc j) p = s≤s (reflect i j (half (power i) (power j) p))

-- The cut heights 1,...,n,...,1 have total n². Peel from
-- the centre to add the next two largest missing charges.
bill : Nat → Nat
bill zero = 0
bill (suc n) = suc n + (n + bill n)

square : ∀ n → bill n ≡ n * n
square zero = refl
square (suc n) rewrite square n = cong (suc n +_) (sym (more n n))
  where
  more : ∀ a b → a * suc b ≡ a + a * b
  more zero b = refl
  more (suc a) b rewrite more a b = cong suc (switch b a (a * b))
    where
    switch : ∀ x y z → x + (y + z) ≡ y + (x + z)
    switch zero y z = refl
    switch (suc x) y z = trans (cong suc (switch x y z)) (sym (shift y (x + z)))
