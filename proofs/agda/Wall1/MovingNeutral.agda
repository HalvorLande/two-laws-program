{-# OPTIONS --safe --without-K #-}

-- What changes if a specialization is allowed to move the neutral z?
-- The target has just one neutral, no binary selector declarations.
module Wall1.MovingNeutral where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import LawV2.SelfContainmentGenerativity using (_⊎_; inl; inr; _×_; _,_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import LawV2.SelfContainmentGenerativity
  using (Fin; fzero; fsuc; ¬_; cong; sym; trans; ⊥-elim)
open import Wall1.OpenNormalization
open import Wall1.FixedNeutral using (Separating; one-fails)

private
  tag : ∀ {n} → Fin n → Term zero
  tag fzero = z
  tag (fsuc i) = R star (tag i)

  normal-tag : ∀ {n} (i : Fin n) → nf (tag i) ≡ tag i
  normal-tag fzero = refl
  normal-tag (fsuc fzero) = refl
  normal-tag (fsuc (fsuc i)) rewrite normal-tag (fsuc i) = refl

  index : ∀ n → Term zero → Fin (suc n)
  index (suc n) (R star t) = fsuc (index n t)
  index _ _ = fzero

  indexed : ∀ n (i : Fin (suc n)) → index n (tag i) ≡ i
  indexed zero fzero = refl
  indexed (suc n) fzero = refl
  indexed (suc n) (fsuc i) rewrite indexed n i = refl

  height : Term zero → Nat
  height star = zero
  height z = zero
  height (R _ t) = suc (height t)

  shorter : Nat → Nat → Bool
  shorter zero zero = false
  shorter zero (suc _) = true
  shorter (suc _) zero = false
  shorter (suc a) (suc b) = shorter a b

  below : ∀ k → shorter k (suc k) ≡ true
  below zero = refl
  below (suc k) = below k

  farther : ∀ a b → shorter a b ≡ false → shorter (suc a) b ≡ false
  farther a zero eq = refl
  farther (suc a) (suc b) eq = farther a b eq

  equal : ∀ k → shorter k k ≡ false
  equal zero = refl
  equal (suc k) = equal k

  above : ∀ n k → shorter (n + k) k ≡ false
  above zero k = equal k
  above (suc n) k = farther (n + k) k (above n k)

  ends : Term zero → Bool
  ends star = false
  ends z = true
  ends (R _ u) = ends u

  is-z : Term zero → Bool
  is-z z = true
  is-z _ = false

-- w = R a t can be any normal nontrivial neutral. Every image is
-- either star or rooted at R. A bare target z is therefore available
-- as a marker. An encoded call has four more right edges than w.
module Moving (a t : Term zero) (live : ends t ≡ true)
              (fixed : nf (R a t) ≡ R a t) where
  w = R a t

  pack : ∀ {n} → Fin n → Term zero → Term zero → Term zero
  pack i p q = R z (R (tag i) (R p (R q w)))

  code : ∀ {n} → Sub n zero
  code = images w (λ i → rec neutral (rec (embed (tag i))
                    (rec first (rec second (embed w)))))

  view : ∀ {n} → Term n → Term zero
  view star = star
  view z = w
  view (R b u) = R (view b) (view u)
  view (ask i p q) = pack i (view p) (view q)

  presents : ∀ {n} (p : Term n) → sub code p ≡ view p
  presents star = refl
  presents z = refl
  presents (R p q) rewrite presents p | presents q = refl
  presents (ask i p q) rewrite presents p | presents q
    | embedded (tag i) (view p) (view q) | embedded w (view p) (view q) = refl

  private
    commutes : ∀ {n} (p q : Term n) →
               contract (view p) (view q) ≡ view (contract p q)
    commutes p star = refl
    commutes p z = refl
    commutes p (R _ _) = refl
    commutes p (ask _ _ _) = refl

    box : ∀ {n} (i : Fin n) p q → nf (pack i p q) ≡ pack i (nf p) (nf q)
    box i p q rewrite fixed | normal-tag i = refl

  normal : ∀ {n} (p : Term n) → nf (view p) ≡ view (nf p)
  normal star = refl
  normal z = fixed
  normal (R p q) rewrite normal p | normal q = commutes (nf p) (nf q)
  normal (ask i p q) rewrite box i (view p) (view q) | normal p | normal q = refl

  private
    -- A right spine ending at star may belong to an unreduced
    -- expression. Among spines ending at z, w has least height.
    guard : Bool → Bool → Bool
    guard true b = b
    guard false _ = false

    short : Term zero → Bool
    short v = guard (ends v) (shorter (height v) (height w))

    tail : short t ≡ true
    tail = trans (cong (λ b → guard b (shorter (height t) (height w))) live) (below (height t))

    tall : ∀ {n} (p : Term n) → ends (view p) ≡ true →
           shorter (height (view p)) (height w) ≡ false
    tall star ()
    tall z e = equal (height w)
    tall (R p q) e = farther (height (view q)) (height w) (tall q e)
    tall (ask i p q) e = above 4 (height w)

    never : ∀ u v → (u ≡ true → v ≡ false) → guard u v ≡ false
    never true v h = h refl
    never false v h = refl

    long : ∀ {n} (p : Term n) → short (view p) ≡ false
    long p = never _ _ (tall p)

    ordinary : ∀ {n} (p : Term n) → is-z (view p) ≡ false
    ordinary star = refl
    ordinary z = refl
    ordinary (R _ _) = refl
    ordinary (ask _ _ _) = refl

    depth : ∀ {n} (i : Fin n) p q → short (R (tag i) (R p (R q w))) ≡ false
    depth i p q = never (ends t) (shorter (3 + height w) (height w)) (λ _ → above 3 (height w))

  decode : ∀ n → Term zero → Term n
  decode n star = star
  decode n z = star
  decode n (R u v) with short v
  ... | true = z
  ... | false with is-z u
  ...   | false = R (decode n u) (decode n v)
  ...   | true with n | v
  ...     | suc m | R k (R p (R q _)) = ask (index m k) (decode (suc m) p) (decode (suc m) q)
  ...     | _ | _ = star

  read : ∀ {n} (p : Term n) → decode n (view p) ≡ p
  read star = refl
  read z rewrite tail = refl
  read (R p q) rewrite long q | ordinary p | read p | read q = refl
  read {suc n} (ask i p q) rewrite depth i (view p) (view q) | indexed n i | read p | read q = refl

  raw : ∀ {n} (p : Term n) → decode n (sub code p) ≡ p
  raw p rewrite presents p = read p

  recover : ∀ {n} (p : Term n) → decode n (nf (sub code p)) ≡ nf p
  recover p rewrite presents p | normal p = read (nf p)

  all-cuts : ∀ {n m} (cs : Chain n m) (p : Term n) →
             resume cs (decode n (nf (sub code p))) ≡ nf (sub (flatten cs) p)
  all-cuts cs p rewrite recover p = replay cs p

  separates : ∀ {n} → Separating (code {n})
  separates {n} p q eq = complete p q (trans (sym (recover p))
    (trans (cong (decode n) (sound eq)) (recover q)))

-- Exact classification for a prescribed, possibly non-normal image.
-- The output observation here is conversion, not literal proof data.
Single : Nat → Term zero → Set
Single n x = Σ (Fin n → Body zero) (λ f → Separating (images x f))

Free : Term zero → Set
Free x = (¬ (x ≈ star)) × (¬ (x ≈ z))

private
  apart : ∀ {n} → ¬ (z {n} ≈ star)
  apart h with sound h
  ... | ()

  terminal : ∀ x → (nf x ≡ star) ⊎ (ends (nf x) ≡ true)
  terminal star = inl refl
  terminal z = inr refl
  terminal (R a u) with nf u | terminal u
  ... | star | _ = terminal a
  ... | z | _ = inr refl
  ... | R b v | inr h = inr h

  change : ∀ {n} (x y : Term zero) (f : Fin n → Body zero) → x ≈ y →
           ∀ p → sub (images x f) p ≈ sub (images y f) p
  change x y f h star = same
  change x y f h z = h
  change x y f h (R p q) = under (change x y f h p) (change x y f h q)
  change x y f h (ask i p q) = respects (f i) (change x y f h p) (change x y f h q)

  shift : ∀ {n} (x y : Term zero) → x ≈ y → Single n y → Single n x
  shift x y h (f , sep) = f , (λ p q eq →
    sep p q (join (back (change x y f h p)) (join eq (change x y f h q))))

  ready : ∀ n (v : Term zero) → nf v ≡ v → Free v →
          (v ≡ star) ⊎ (ends v ≡ true) → Single n v
  ready n star e (ns , nz) h = ⊥-elim (ns same)
  ready n z e (ns , nz) h = ⊥-elim (nz same)
  ready n (R a t) e free (inr live) = body M.code , M.separates
    where module M = Moving a t live e

can : ∀ n x → Free x → Single n x
can n x (ns , nz) = shift x (nf x) (reduces x)
  (ready n (nf x) (idempotent x)
    ((λ h → ns (join (reduces x) h)) , (λ h → nz (join (reduces x) h)))
    (terminal x))

only : ∀ n x → Single (suc n) x → Free x
only n x (f , sep) = (λ h → apart (sep z star h)) ,
                      (λ h → one-fails (images x f) h sep)

-- Closing the old z loses z versus star even with an arbitrary
-- family of tests, provided every member closes that same source z.
closed-loss : ∀ {n} {I : Set} (suite : I → Sub n zero) →
              (∀ i → image (suite i) ≈ star) →
              ¬ (∀ p q → (∀ i → sub (suite i) p ≈ sub (suite i) q) → p ≈ q)
closed-loss suite h sep = apart (sep z star h)

module Simple = Moving star z refl refl
