{-# OPTIONS --safe --without-K #-}

module Wall1.FunIndexBackendWords where

-- Repeated use with the same free Unit index. The representation
-- recovers arbitrarily many positions and their length from a single
-- result class. It does not construct an internal decoding function.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import LawV2.GenericSubstitutionNaturality
open import LawV2.SelfContainmentGenerativity using (inl; inr)
open import Wall1.ReflectBackend using (_×_; Lookup)
open import Wall1.ReflectReduction using (Strict)
open import Wall1.ReadoutReceiptObservation using (const)
open import Wall1.CompositionSyntax using (under)
open import Wall1.FunIndexBackend using
  (d; C; d-ok; constant-use; d-map; d-point; d-all; d-build; view-d; open-d; fired; erased)
open import Wall1.TransportJoin using (_≈_; join; same; via; back; forward)
open import Wall1.TransportCongruence using (apps; to-normal)
import Wall1.ConsumerSyntax as K
import Wall1.FunIndexPublic as P
open K using (use; Steps; plus-compute; done; more; ap₁; ap₂; Empty)

private variable
  V T : Set
  i : V
  α : V → Nat
  A z x x′ y y′ u : KTm V
  xs ys : List (KTm V)
  L : Lookup V

word : KTm V → KTm V → List (KTm V) → KTm V
word A z [] = z
word A z (y ∷ ys) = d A (word A z ys) y

-- packet A z x (y ∷ []) is literally C A z x y. A constant head
-- x lets even the empty list be represented by a payload result.
packet : KTm V → KTm V → KTm V → List (KTm V) → KTm V
packet A z x ys = use (const k-unit-ty A) x (word A z ys)

singleton : packet A z x (y ∷ []) ≡ C A z x y
singleton = refl

data All {X : Set} (Q : X → Set) : List X → Set where
  nil : All Q []
  cons : ∀ {x xs} → Q x → All Q xs → All Q (x ∷ xs)

word-ok : Strict L A (k-sort 0) → Strict L z k-unit-ty → All (λ y → Strict L y A) ys →
          Strict L (word A z ys) k-unit-ty
word-ok f h nil = h
word-ok f h (cons p q) = d-ok f (word-ok f h q) p

packet-ok : Strict L A (k-sort 0) → Strict L z k-unit-ty → Strict L x A →
            All (λ y → Strict L y A) ys → Strict L (packet A z x ys) A
packet-ok f h p q = constant-use f p (word-ok f h q)

Public = P.Public

word-public : Public α 0 A → Public α 0 z → All (Public α 0) ys → Public α 0 (word A z ys)
word-public f h nil = h
word-public f h (cons p q) = P.app
  (P.call (P.ren free (λ _ → refl) (P.pi f P.unit)) (P.lam f P.point) (word-public f h q)) p

packet-public : Public α 0 A → Public α 0 z → Public α 0 x →
                All (Public α 0) ys → Public α 0 (packet A z x ys)
packet-public f h p q = P.call (P.ren free (λ _ → refl) f) p (word-public f h q)

images : Sub V T → List (KTm V) → List (KTm T)
images σ [] = []
images σ (x ∷ xs) = subst σ x ∷ images σ xs

word-map : (σ : Sub V T) → ∀ A z ys →
           subst σ (word A z ys) ≡ word (subst σ A) (subst σ z) (images σ ys)
word-map σ A z [] = refl
word-map σ A z (y ∷ ys) rewrite d-map σ A (word A z ys) y | word-map σ A z ys = refl

packet-map : (σ : Sub V T) → ∀ A z x ys →
             subst σ (packet A z x ys) ≡ packet (subst σ A) (subst σ z) (subst σ x) (images σ ys)
packet-map σ A z x ys rewrite word-map σ A z ys | under σ A = refl

-- Specializing to any index in the point class loses the entire word.
word-point : z ≈ k-unit → ∀ ys → word A z ys ≈ k-unit
word-point h [] = h
word-point h (_ ∷ ys) = d-point (word-point h ys)

packet-point : z ≈ k-unit → ∀ ys → packet A z x ys ≈ x
packet-point h ys = via (apps same (word-point h ys)) (forward (more (K.compute refl) done))

d-requires : d A z y ≈ k-unit → z ≈ k-unit
d-requires h with view-d (to-normal (λ ()) h)
... | erased _ p = forward p

word-requires : ∀ ys → word A z ys ≈ k-unit → z ≈ k-unit
word-requires [] h = h
word-requires (_ ∷ ys) h = word-requires ys (d-requires h)

-- An external comparison can read the last-applied letter and the
-- residual index. The free index at the end is distinct from every
-- application result, so length also survives.
data Matches {V : Set} : List (KTm V) → List (KTm V) → Set where
  empty : Matches [] []
  pair : ∀ {x y xs ys} → x ≈ y → Matches xs ys → Matches (x ∷ xs) (y ∷ ys)

word-build : Matches xs ys → word A z xs ≈ word A z ys
word-build empty = same
word-build (pair p q) = d-build (word-build q , inr p)

private
  absurd : ∀ {X : Set} → Empty → X
  absurd ()

  no-point : k-var i ≈ k-unit → Empty
  no-point h with to-normal (λ ()) h
  ... | more () _

  no-d : d A z y ≈ k-var i → Empty
  no-d h with view-d (to-normal (λ ()) h)
  ... | ()

word-reflects : ∀ xs ys → word A (k-var i) xs ≈ word A (k-var i) ys → Matches xs ys
word-reflects [] [] e = empty
word-reflects [] (y ∷ ys) e = absurd (no-d (back e))
word-reflects (x ∷ xs) [] e = absurd (no-d e)
word-reflects (x ∷ xs) (y ∷ ys) e with d-all e
... | h , inl p = absurd (no-point (word-requires xs p))
... | h , inr p = pair p (word-reflects xs ys h)

private
  -- A packet has arbitrary method and index. The constructor step
  -- can erase the index only if the index reaches the point.
  data View {V : Set} (x z : KTm V) : KTm V → Set where
    kept : ∀ {p a b} → Steps plus-compute x a → Steps plus-compute z b → View x z (use p a b)
    lost : ∀ {t} → Steps plus-compute z k-unit → View x z t

  inspect : ∀ {p} → Steps plus-compute (use p x z) u → View x z u
  inspect done = kept done done
  inspect (more (K.compute _) _) = lost done
  inspect (more (ap₁ (ap₁ (ap₁ ()))) _)
  inspect (more (ap₁ (ap₁ (ap₂ _))) q) = inspect q
  inspect (more (ap₁ (ap₂ s)) q) with inspect q
  ... | lost p = lost p
  ... | kept p r = kept (more s p) r
  inspect (more (ap₂ s) q) with inspect q
  ... | lost p = lost (more s p)
  ... | kept p r = kept p (more s r)

packet-reflects : ∀ xs ys → packet A (k-var i) x xs ≈ packet A (k-var i) x′ ys →
                  (x ≈ x′) × Matches xs ys
packet-reflects xs ys (join _ p q) with inspect p | inspect q
... | lost r | _ = absurd (no-point (word-requires xs (forward r)))
... | kept _ _ | lost r = absurd (no-point (word-requires ys (forward r)))
... | kept a b | kept c e = join _ a c , word-reflects xs ys (join _ b e)

packet-build : (x ≈ x′) × Matches xs ys → packet A z x xs ≈ packet A z x′ ys
packet-build (h , q) = apps (apps same h) (word-build q)
