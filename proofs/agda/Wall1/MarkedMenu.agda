{-# OPTIONS --safe --without-K #-}

module Wall1.MarkedMenu where

-- With just one source pin, the remaining positions can be
-- interchangeable. In that case one public question can be enough.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.SelfContainmentGenerativity
  using (⊥; ¬_; _×_; _,_; _⊎_; inl; inr; cong; sym; trans; subst; Iso; iso-to-inj)
open Iso
open import Wall1.Reconciliation using (module Pair; _then_; reverse)
open import Wall1.PublicMenu using (module Menu)

module Marked {X Y Q V : Set} (x : X)
              (offer : Q → Iso X Y) (view : Q → Y → V) where
  open Pair X Y
  open Menu offer view using (PolicyType; Reads; role)

  -- Source changes that respect its own mark must also preserve
  -- admission. The target is fixed in this particular transformation.
  Source : PolicyType → Set
  Source A = (a : Iso X X) → to a x ≡ x → (y : Y) (f : Link) →
             A y f → A y (reverse a then f)

  -- All unmarked positions are in one orbit of this stabilizer.
  Homogeneous : Set
  Homogeneous = (u v : X) → ¬ (u ≡ x) → ¬ (v ≡ x) →
    Σ (Iso X X) (λ a → (to a x ≡ x) × (to a u ≡ v))

  DecPin : Set
  DecPin = (u : X) → (u ≡ x) ⊎ ¬ (u ≡ x)

  -- A fixed challenge that cannot settle the coincidence test.
  -- The view equality refers to the actual inputs available to the
  -- verdict, not to observations that might be made after delivery.
  record Hidden : Set where
    constructor hide
    field
      q : Q
      v : Y
      other : ¬ (v ≡ to (offer q) x)
      same : view q (to (offer q) x) ≡ view q v

  -- Complementary positive evidence when all named queries separate
  -- the hit case. No finite enumeration is built into either type.
  Visible : Set
  Visible = (q : Q) (v : Y) → view q (to (offer q) x) ≡ view q v → v ≡ to (offer q) x

  module Positive (h : Hidden) (dec : DecPin) (hom : Homogeneous)
                  (A : PolicyType) (cov : Policy.Covariant A) (src : Source A)
                  (reads : Reads A) where
    open Hidden h
    module P = Policy A

    open Menu.Reduce offer view A cov
    f = offer q
    u = role f v

    unmarked : ¬ (u ≡ x)
    unmarked p = other (trans (sym (to-from f v)) (cong (to f) p))

    shift : (r s : X) → ¬ (r ≡ x) → ¬ (s ≡ x) → Row r → Row s
    shift r s nr ns (g , ok) with hom r s nr ns
    ... | a , fixes , moves = (reverse a then g) ,
      subst (λ z → A z (reverse a then g))
        (cong (to g) (sym (trans (cong (from a) (sym moves)) (from-to a r))))
        (src a fixes (to g r) g ok)

    -- Either direction of the one hidden query suffices to transfer
    -- a permission from one orbit to the other.
    outward : Row x → Row u
    outward ok = encode v f (reads q (to f x) v same
      (decode (to f x) f (subst Row (sym (from-to f x)) ok)))

    inward : Row u → Row x
    inward ok = subst Row (from-to f x)
      (encode (to f x) f (reads q v (to f x) (sym same) (decode v f ok)))

    to-pin : (r : X) → Row r → Row x
    to-pin r ok with dec r
    ... | inl p = subst Row p ok
    ... | inr nr = inward (shift r u nr unmarked ok)

    from-pin : (s : X) → Row x → Row s
    from-pin s ok with dec s
    ... | inl p = subst Row (sym p) ok
    ... | inr ns = shift u s unmarked ns (outward ok)

    full : P.Available → (z : Y) (g : Link) → A z g
    full (y , k , ok) z g =
      decode z g (from-pin (role g z) (to-pin (role k y) (encode y k ok)))

    blind : P.Blind
    blind y z g ok = full (y , g , ok) z g

    -- Use transitivity of target coordinates plus one other position
    -- to obtain the operational split at any desired pin.
    split-at : P.Available → (y : Y) →
               ((s t : Y) → Σ (Iso Y Y) (λ b → to b s ≡ t)) →
               (z : Y) → ¬ (z ≡ y) → P.At.Split x y
    split-at a y reach z ne = P.At.force x y cov blind a reach z ne

  -- If every visible query can already settle coincidence, admission
  -- of hits only respects both endpoint symmetries and all public tests.
  module Negative (vis : Visible) where
    module H = Shared x
    covariant : Policy.Covariant (Hit x)
    covariant = H.covariant

    source : Source (Hit x)
    source a fixes y f p = trans (cong (to f)
      (trans (cong (from a) (sym fixes)) (from-to a x))) p

    reads : Reads (Hit x)
    reads q y v eq hit = sym (vis q v (trans (cong (view q) hit) eq))

    nonempty : Link → H.P.Available
    nonempty f = to f x , f , refl

    one : ∀ y → ¬ H.P.At.Split x y
    one = H.no-split

  -- An exact decision in a finite interface with decidable views.
  -- Ask for a scan of all named challenge / alternative-pin pairs.
  open import Agda.Builtin.List using (List; []; _∷_)

  data Member (z : Q × Y) : List (Q × Y) → Set where
    here : ∀ {zs} → Member z (z ∷ zs)
    there : ∀ {w zs} → Member z zs → Member z (w ∷ zs)

  Scan : List (Q × Y) → Set
  Scan xs = (q : Q) (v : Y) → Member (q , v) xs →
    view q (to (offer q) x) ≡ view q v → v ≡ to (offer q) x

  module Finite (eqY : (s t : Y) → (s ≡ t) ⊎ ¬ (s ≡ t))
                (eqV : (s t : V) → (s ≡ t) ⊎ ¬ (s ≡ t)) where
    run : (xs : List (Q × Y)) → Hidden ⊎ Scan xs
    run [] = inr (λ q v ())
    run ((q , v) ∷ xs) with run xs
    ... | inl h = inl h
    ... | inr tail with eqY v (to (offer q) x)
    ...   | inl p = inr λ { .q .v here _ → p ; s t (there m) → tail s t m }
    ...   | inr np with eqV (view q (to (offer q) x)) (view q v)
    ...     | inl eq = inl (hide q v np eq)
    ...     | inr ne = inr λ { .q .v here eq → absurd (ne eq) ; s t (there m) → tail s t m }
      where
      absurd : ∀ {B : Set} → ⊥ → B
      absurd ()

    decide : (xs : List (Q × Y)) → ((z : Q × Y) → Member z xs) → Hidden ⊎ Visible
    decide xs cover with run xs
    ... | inl h = inl h
    ... | inr ok = inr (λ q v → ok q v (cover (q , v)))
