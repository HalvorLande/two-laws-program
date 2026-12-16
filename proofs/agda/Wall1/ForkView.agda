{-# OPTIONS --safe --without-K #-}

module Wall1.ForkView where

-- Canonical representatives of the three stock observations at each
-- position. Split is already exact in the wrapped profile.
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.GenericSubstitutionNaturality using (cong; cong₂; trans; sym)
open import Wall1.SpecializeCode public

private variable
  n : Nat
  r : Profile

data Level : Set where blind split full : Level

infixr 5 _∷ᵖ_
data Plan : Nat → Set where
  nil : Plan zero
  _∷ᵖ_ : Level → Plan n → Plan (suc n)

mask : Level → Digit r → Digit r
mask blind _ = hold
mask split raw = move
mask split move = move
mask split hold = hold
mask full d = d

see : Plan n → Word r n → Word r n
see nil [] = []
see (p ∷ᵖ s) (d ∷ w) = mask p d ∷ see s w

uniform : Level → (n : Nat) → Plan n
uniform p zero = nil
uniform p (suc n) = p ∷ᵖ uniform p n

private
  choose : ∀ {A : Set} → Level → Level → A → A → A
  choose blind q x y = y
  choose split blind x y = x
  choose split split x y = x
  choose split full x y = y
  choose full q x y = x

meet join : Level → Level → Level
meet p q = choose p q q p
join p q = choose p q p q

common joint : Plan n → Plan n → Plan n
common nil nil = nil
common (p ∷ᵖ s) (q ∷ᵖ t) = meet p q ∷ᵖ common s t
joint nil nil = nil
joint (p ∷ᵖ s) (q ∷ᵖ t) = join p q ∷ᵖ joint s t

-- Taking both projections in either order gives their common view.
mask-meet : (p q : Level) (d : Digit r) → mask p (mask q d) ≡ mask (meet p q) d
mask-meet blind q d = refl
mask-meet full q d = refl
mask-meet split blind d = refl
mask-meet split full d = refl
mask-meet split split raw = refl
mask-meet split split move = refl
mask-meet split split hold = refl

see-common : (s t : Plan n) (x : Word r n) → see s (see t x) ≡ see (common s t) x
see-common nil nil [] = refl
see-common (p ∷ᵖ s) (q ∷ᵖ t) (d ∷ x) = cong₂ _∷_ (mask-meet p q d) (see-common s t x)

common-sym : (s t : Plan n) → common s t ≡ common t s
common-sym nil nil = refl
common-sym (p ∷ᵖ s) (q ∷ᵖ t) = cong₂ _∷ᵖ_ (swap p q) (common-sym s t)
  where
  swap : ∀ i j → meet i j ≡ meet j i
  swap blind blind = refl
  swap blind split = refl
  swap blind full = refl
  swap split blind = refl
  swap split split = refl
  swap split full = refl
  swap full blind = refl
  swap full split = refl
  swap full full = refl

commute : (s t : Plan n) (x : Word r n) → see s (see t x) ≡ see t (see s x)
commute s t x = trans (see-common s t x)
  (trans (cong (λ p → see p x) (common-sym s t)) (sym (see-common t s x)))

-- Candidates are given by arbitrary independent histories x,y.
-- Only their projected words are available for the actual merge.
merge : Plan n → Plan n → Word r n → Word r n → Word r n
merge nil nil [] [] = []
merge (p ∷ᵖ s) (q ∷ᵖ t) (d ∷ x) (e ∷ y) = choose p q d e ∷ merge s t x y

recover : (s t : Plan n) (x : Word r n) → merge s t (see s x) (see t x) ≡ see (joint s t) x
recover nil nil [] = refl
recover (p ∷ᵖ s) (q ∷ᵖ t) (d ∷ x) = cong₂ _∷_ (step p q d) (recover s t x)
  where
  step : (i j : Level) (a : Digit _) → choose i j (mask i a) (mask j a) ≡ mask (join i j) a
  step blind j a = refl
  step full j a = refl
  step split blind a = refl
  step split split a = refl
  step split full a = refl

Compatible : Plan n → Plan n → Word r n → Word r n → Set
Compatible s t x y = see (common s t) x ≡ see (common s t) y

Realizes : Plan n → Plan n → Word r n → Word r n → Word r n → Set
Realizes s t x y w = Σ (see s w ≡ see s x) (λ _ → see t w ≡ see t y)

glue : Plan n → Plan n → Word r n → Word r n → Word r n
glue s t x y = merge s t (see s x) (see t y)

necessary : (s t : Plan n) (x y w : Word r n) → Realizes s t x y w → Compatible s t x y
necessary s t x y w (h , k) = trans (sym (see-common s t x))
  (trans (commute s t x) (trans (cong (see t) (sym h))
    (trans (commute t s w) (trans (cong (see s) k) (see-common s t y)))))

private
  idem : (i : Level) (a : Digit r) → mask i (mask i a) ≡ mask i a
  idem blind a = refl
  idem split a = mask-meet split split a
  idem full a = refl

  left : (i j : Level) (a b : Digit r) → mask (meet i j) a ≡ mask (meet i j) b →
         mask i (choose i j (mask i a) (mask j b)) ≡ mask i a
  left blind j a b e = refl
  left full j a b e = refl
  left split blind a b e = idem split a
  left split split a b e = idem split a
  left split full a b e = sym e

  right : (i j : Level) (a b : Digit r) → mask (meet i j) a ≡ mask (meet i j) b →
          mask j (choose i j (mask i a) (mask j b)) ≡ mask j b
  right blind j a b e = idem j b
  right full j a b e = e
  right split blind a b e = refl
  right split split a b e = trans (idem split a) e
  right split full a b e = refl

  parts : ∀ {d e : Digit r} {x y : Word r n} → d ∷ x ≡ e ∷ y → Σ (d ≡ e) (λ _ → x ≡ y)
  parts refl = refl , refl

sufficient : (s t : Plan n) (x y : Word r n) → Compatible s t x y → Realizes s t x y (glue s t x y)
sufficient nil nil [] [] _ = refl , refl
sufficient (p ∷ᵖ s) (q ∷ᵖ t) (d ∷ x) (e ∷ y) h =
  cong₂ _∷_ (left p q d e (fst (parts h))) (fst tail) ,
  cong₂ _∷_ (right p q d e (fst (parts h))) (snd tail)
  where tail = sufficient s t x y (snd (parts h))

-- The witness is unique at the finest jointly visible level. It need
-- not be unique as an unprojected history.
unique-joint : (s t : Plan n) (x y w : Word r n) → Realizes s t x y w →
               see (joint s t) w ≡ glue s t x y
unique-joint s t x y w (h , k) = trans (sym (recover s t w)) (cong₂ (merge s t) h k)

joint-left : (s t : Plan n) (w : Word r n) → see s (see (joint s t) w) ≡ see s w
joint-left s t w = trans (cong (see s) (sym (recover s t w))) (fst (sufficient s t w w refl))

joint-right : (s t : Plan n) (w : Word r n) → see t (see (joint s t) w) ≡ see t w
joint-right s t w = trans (cong (see t) (sym (recover s t w))) (snd (sufficient s t w w refl))
