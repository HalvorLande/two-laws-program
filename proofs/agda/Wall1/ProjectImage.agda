{-# OPTIONS --safe --without-K #-}

module Wall1.ProjectImage where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.GenericSubstitutionNaturality
open import LawV2.SelfContainmentGenerativity using (_⊎_; inl; inr)
open import Wall1.ReflectBackend using (_×_)
open import Wall1.FunIndexBackend using (C; C-map; C-point; C-exact; C-agree)
open import Wall1.TransportJoin using (_≈_; same; via; back; forward; unique)
open import Wall1.TransportCongruence using (move; apps; ren; by-eq; respect; to-normal)
open import Wall1.FunIndexBackendClients using (Agree; sub)
open import Wall1.ConsumerSyntax using (Empty)
import Wall1.ConsumerSyntax as K

-- Input to an external observer consists of A, r, and a represented
-- term t. An explicit presentation witnesses membership. Observers
-- must give the same result at every choice of witnesses.
record Image (V : Set) : Set where
  constructor pack
  field
    carrier index term left right : KTm V
    witness : term ≈ C carrier index left right
open Image public

private variable
  U V W : Set
  a b c : Image V
  A B r s x y u v : KTm V

packet : (A r x y : KTm V) → Image V
packet A r x y = pack A r (C A r x y) x y same

infix 4 _≃_
_≃_ : Image V → Image V → Set
a ≃ b = (carrier a ≈ carrier b) × (index a ≈ index b) × (term a ≈ term b)

refl-image : a ≃ a
refl-image = same , same , same

same-C : A ≈ B → r ≈ s → C A r x y ≈ C B s x y
same-C h k = apps (apps (apps same (respect K.lam₂ (ren free h))) same)
  (apps (apps (apps (apps same (respect K.lam₂ (ren free (respect K.pi₁ h))))
                    (respect K.lam₁ h)) k) same)

-- This is the full equivalence relation on presentations even when
-- the carrier and index have been converted independently.
read : a ≃ b → (left a ≈ left b) × ((index a ≈ k-unit) ⊎ (right a ≈ right b))
read {a = a} {b = b} (h , k , q) =
  C-exact {A = carrier a} {z = index a} {x = left a} {y = right a} {x′ = left b} {y′ = right b} (via (back (witness a)) (via q (via (witness b) (back (same-C {x = left b} {y = right b} h k)))))

write : carrier a ≈ carrier b → index a ≈ index b → left a ≈ left b →
        ((index a ≈ k-unit) ⊎ (right a ≈ right b)) → a ≃ b
write {a = a} {b} h k e p =
  h , k , via (witness a) (via (C-agree {z = index a} {A = carrier a} (e , p)) (via (same-C {x = left b} {y = right b} h k) (back (witness b))))

first : a ≃ b → left a ≈ left b
first {a = a} {b} h = fst (read {a = a} {b} h)

Live : KTm V → Set
Live r = r ≈ k-unit → Empty

exclusive : ∀ {Y : Set} → Live r → ((r ≈ k-unit) ⊎ Y) → Y
exclusive h (inl p) = absurd (h p)
  where
  absurd : ∀ {X : Set} → Empty → X
  absurd ()
exclusive h (inr p) = p

second : Live (index a) → a ≃ b → right a ≈ right b
second {a = a} {b} h e = exclusive h (snd (read {a = a} {b} e))

-- No fresh indices are held fixed by these substitutions.
act : Sub V W → Image V → Image W
act σ (pack A r t x y e) = pack (subst σ A) (subst σ r) (subst σ t)
  (subst σ x) (subst σ y) (via (move σ e) (by-eq (C-map σ A r x y)))

congruent : ∀ {σ τ : Sub V W} → Agree σ τ → a ≃ b → act σ a ≃ act τ b
congruent {a = a} {b} {σ} {τ} h (d , e , q) =
  via (move σ d) (sub h (carrier b)) ,
  via (move σ e) (sub h (index b)) ,
  via (move σ q) (sub h (term b))

identity : ∀ (a : Image V) → act id-sub a ≃ a
identity a = by-eq (subst-id (carrier a)) , by-eq (subst-id (index a)) , by-eq (subst-id (term a))

compose : ∀ (τ : Sub V W) (σ : Sub U V) (a : Image U) →
          act τ (act σ a) ≃ act (τ ∘s σ) a
compose τ σ a = by-eq (subst-comp τ σ (carrier a)) , by-eq (subst-comp τ σ (index a)) , by-eq (subst-comp τ σ (term a))

data Key : Set where
  A₀ r₀ x₀ y₀ : Key

generic = packet (k-var A₀) (k-var r₀) (k-var x₀) (k-var y₀)

fill : Image V → Sub Key V
fill a A₀ = carrier a
fill a r₀ = index a
fill a x₀ = left a
fill a y₀ = right a

instantiate : (a : Image V) → act (fill a) generic ≃ a
instantiate a = same , same , via (by-eq (C-map (fill a) (k-var A₀) (k-var r₀)
                                    (k-var x₀) (k-var y₀))) (back (witness a))

square : ∀ (σ : Sub V W) (a : Image V) → Agree (σ ∘s fill a) (fill (act σ a))
square σ a A₀ = same
square σ a r₀ = same
square σ a x₀ = same
square σ a y₀ = same

-- Two generic images differing only at the invisible position.
close pin : Sub Key Key
close r₀ = k-unit
close x = k-var x
pin y₀ = k-var x₀
pin x = close x

equation : act close generic ≃ act pin generic
equation = write {a = act close generic} {act pin generic} same same same (inl same)

