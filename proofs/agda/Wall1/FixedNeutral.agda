{-# OPTIONS --safe --without-K #-}

module Wall1.FixedNeutral where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import LawV2.SelfContainmentGenerativity using (Fin; fzero; fsuc; ¬_; cong; sym; trans)
open import Wall1.OpenNormalization

-- The source may use R itself, in addition to the selectors. The
-- receiver gets observations in the smaller context with z still open
-- and no selector remaining. Both tests fix z and are independent of
-- the source term. Only constructor beta and congruence are used.
private
  N : Term zero → Term zero → Term zero
  N a b = R a (R b z)

  tag : ∀ {n} → Fin n → Term zero
  tag fzero = z
  tag (fsuc i) = N star (tag i)

  label : ∀ {n} → Bool → Fin n → Term zero
  label false _ = star
  label true i = tag i

  box : Body zero → Body zero → Body zero
  box u v = rec u (rec v neutral)

  test : ∀ {n} → Bool → Sub n zero
  test b = images z (λ i → box (embed (label b i)) (box first second))

plain tagged : ∀ {n} → Sub n zero
plain = test false
tagged = test true

private
  view : ∀ {n} → Bool → Term n → Term zero
  view b star = star
  view b z = z
  view b (R a x) = R (view b a) (view b x)
  view b (ask i p q) = N (label b i) (N (view b p) (view b q))

  presents : ∀ {n} b (p : Term n) → sub (test b) p ≡ view b p
  presents b star = refl
  presents b z = refl
  presents b (R p q) rewrite presents b p | presents b q = refl
  presents b (ask i p q) rewrite presents b p | presents b q =
    cong (λ t → N t (N (view b p) (view b q))) (embedded (label b i) (view b p) (view b q))

  normal-tag : ∀ {n} (i : Fin n) → nf (tag i) ≡ tag i
  normal-tag fzero = refl
  normal-tag (fsuc i) rewrite normal-tag i = refl

  normal-label : ∀ {n} b (i : Fin n) → nf (label b i) ≡ label b i
  normal-label false _ = refl
  normal-label true i = normal-tag i

  -- No new beta redex arises from replacing a selector.
  commutes : ∀ {n} b (p q : Term n) →
            contract (view b p) (view b q) ≡ view b (contract p q)
  commutes b p star = refl
  commutes b p z = refl
  commutes b p (R _ _) = refl
  commutes b p (ask _ _ _) = refl

  normal : ∀ {n} b (p : Term n) → nf (view b p) ≡ view b (nf p)
  normal b star = refl
  normal b z = refl
  normal b (R p q) rewrite normal b p | normal b q = commutes b (nf p) (nf q)
  normal b (ask i p q) rewrite normal-label b i | normal b p | normal b q = refl

  index : ∀ n → Term zero → Fin (suc n)
  index (suc n) (R star (R t z)) = fsuc (index n t)
  index _ _ = fzero

  indexed : ∀ n (i : Fin (suc n)) → index n (tag i) ≡ i
  indexed zero fzero = refl
  indexed (suc n) fzero = refl
  indexed (suc n) (fsuc i) rewrite indexed n i = refl

  -- At an ordinary R(a,x) the two images of a are either both star
  -- or both non-star. At a selector the first is star, the other a tag.
  marker : ∀ n → Term zero → Term zero → Maybe (Fin n)
  marker _ star star = nothing
  marker _ z _ = nothing
  marker _ (R _ _) _ = nothing
  marker zero _ _ = nothing
  marker (suc n) star t = just (index n t)

  ordinary : ∀ {n} (p : Term n) → marker n (view false p) (view true p) ≡ nothing
  ordinary star = refl
  ordinary z = refl
  ordinary (R _ _) = refl
  ordinary (ask _ _ _) = refl

  special : ∀ {n} (i : Fin n) → marker n star (tag i) ≡ just i
  special {suc n} fzero = cong just (indexed n fzero)
  special {suc n} (fsuc i) = cong just (indexed n (fsuc i))

-- Defaults for malformed pairs of observations are immaterial.
decode : ∀ n → Term zero → Term zero → Term n
decode n star _ = star
decode n z _ = z
decode n (R _ _) star = star
decode n (R _ _) z = star
decode n (R a x) (R b y) with marker n a b
... | nothing = R (decode n a b) (decode n x y)
... | just i with x | y
...   | R (R l (R r z)) z | R (R u (R v z)) z = ask i (decode n l u) (decode n r v)
...   | _ | _ = star

private
  read : ∀ {n} (p : Term n) → decode n (view false p) (view true p) ≡ p
  read star = refl
  read z = refl
  read (R p q) rewrite ordinary p | read p | read q = refl
  read (ask i p q) rewrite special i | read p | read q = refl

raw : ∀ {n} (p : Term n) → decode n (sub plain p) (sub tagged p) ≡ p
raw p rewrite presents false p | presents true p = read p

recover : ∀ {n} (p : Term n) → decode n (nf (sub plain p)) (nf (sub tagged p)) ≡ nf p
recover p rewrite presents false p | presents true p | normal false p | normal true p = read (nf p)

raw-separates : ∀ {n} (p q : Term n) →
                sub plain p ≡ sub plain q → sub tagged p ≡ sub tagged q → p ≡ q
raw-separates {n} p q a b = trans (sym (raw p))
  (trans (cong (λ x → decode n x (sub tagged p)) a)
    (trans (cong (decode n (sub plain q)) b) (raw q)))

separates : ∀ {n} (p q : Term n) →
            sub plain p ≈ sub plain q → sub tagged p ≈ sub tagged q → p ≈ q
separates {n} p q a b = complete p q (trans (sym (recover p)) (trans equal (recover q)))
  where
  equal : decode n (nf (sub plain p)) (nf (sub tagged p)) ≡
          decode n (nf (sub plain q)) (nf (sub tagged q))
  equal rewrite sound a | sound b = refl

-- The two open responses also suffice to answer any later sequence
-- of substitutions externally, even if selectors may then be added.
all-cuts : ∀ {n m} (cs : Chain n m) (p : Term n) →
           resume cs (decode n (nf (sub plain p)) (nf (sub tagged p))) ≡
           nf (sub (flatten cs) p)
all-cuts cs p rewrite recover p = replay cs p

-- Sharpness for any one assignment fixing z. Its output can itself
-- be written as a selector-free source term. A single selector call
-- and this spelling of its image remain different even modulo beta.
private
  lift : ∀ {n} → Term zero → Term n
  lift star = star
  lift z = z
  lift (R a x) = R (lift a) (lift x)

  lift-step : ∀ {n} a x → contract (lift {n} a) (lift x) ≡ lift (contract a x)
  lift-step a star = refl
  lift-step a z = refl
  lift-step a (R _ _) = refl

  lift-normal : ∀ {n} t → nf (lift {n} t) ≡ lift (nf t)
  lift-normal star = refl
  lift-normal z = refl
  lift-normal {n} (R a x) rewrite lift-normal {n} a | lift-normal {n} x = lift-step (nf a) (nf x)

  source : ∀ {n} → Term (suc n)
  source = ask fzero star star

  different : ∀ {n} t → ¬ (source {n} ≡ lift t)
  different star ()
  different z ()
  different (R _ _) ()

  fixed-raw : ∀ {n} (σ : Sub n zero) → image σ ≡ z → ∀ t → sub σ (lift t) ≡ t
  fixed-raw σ e star = refl
  fixed-raw σ e z = e
  fixed-raw σ e (R a x) rewrite fixed-raw σ e a | fixed-raw σ e x = refl

  fixed : ∀ {n} (σ : Sub n zero) → image σ ≈ z → ∀ t → sub σ (lift t) ≈ t
  fixed σ e star = same
  fixed σ e z = e
  fixed σ e (R a x) = under (fixed σ e a) (fixed σ e x)

RawSeparating : ∀ {n} → Sub n zero → Set
RawSeparating σ = ∀ p q → sub σ p ≡ sub σ q → p ≡ q

Separating : ∀ {n} → Sub n zero → Set
Separating σ = ∀ p q → sub σ p ≈ sub σ q → p ≈ q

one-fails-raw : ∀ {n} (σ : Sub (suc n) zero) → image σ ≡ z → ¬ RawSeparating σ
one-fails-raw σ e sep = different t (sep source (lift t) (sym (fixed-raw σ e t)))
  where t = sub σ source

one-fails : ∀ {n} (σ : Sub (suc n) zero) → image σ ≈ z → ¬ Separating σ
one-fails σ e sep = different (nf t)
  (trans (sound (sep source (lift t) (back (fixed σ e t)))) (lift-normal t))
  where t = sub σ source

-- At arity zero the identity is itself a z-only test. Even here
-- accepting all pairs without any observation loses star versus z.
zero-raw : RawSeparating identity
zero-raw p q e = trans (sym (unchanged p)) (trans e (unchanged q))

zero-separates : Separating identity
zero-separates p q e = join (back (identical (unchanged p))) (join e (identical (unchanged q)))

no-tests-fail : ∀ n → ¬ ((p q : Term n) → p ≈ q)
no-tests-fail n h = distinct (sound (h star z))
  where
  distinct : ¬ (star {n} ≡ z)
  distinct ()
