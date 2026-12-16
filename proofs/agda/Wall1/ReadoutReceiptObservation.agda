{-# OPTIONS --safe --without-K #-}

module Wall1.ReadoutReceiptObservation where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.GenericSubstitutionNaturality
open import Wall1.ReflectBackend using (Lookup; add; _×_; split; result)
open import Wall1.ReflectReduction using (Strict)
open import Wall1.ReflectAssignment using (app-cong)
open import Wall1.CompositionSyntax using (here; up; cut; one; drop; under)
import Wall1.ReflectReduction as D
import Wall1.ConsumerSyntax as K
import Wall1.SpecializeDiamond as S
open S using (_≈_; _↠_; via; same; by-eq; back; forward; respect; stop; step; stay; move)

open import Wall1.ReadoutReceipt
open import Wall1.ReflectProbe using (observe)
open S using (meet)

private variable
  V W : Set
  A B l r p q a b x y u v : KTm V

-- Which part of the original data can be recovered by observing a
-- stored term up to stock conversion? No normalization assumption.
private
  data Lam {V : Set} : KTm V → Set where
    lam : ∀ A t → Lam (k-lam A t)

  still : ∀ {t} → k-lam A t ↠ u → Lam u
  still stop = lam _ _
  still (step (S.lam _ _) r) = still r

  parts : ∀ {a b} → k-lam A a ↠ k-lam B b → (A ↠ B) × (a ↠ b)
  parts stop = stop , stop
  parts (step (S.lam p q) r) with parts r
  ... | s , t = step p s , step q t

  divide : ∀ {a b} → k-lam A a ≈ k-lam B b → (A ≈ B) × (a ≈ b)
  divide (meet _ p q) with still p
  ... | lam _ _ with parts p | parts q
  ... | a , b | c , d = meet _ a c , meet _ b d

  lambdas : ∀ {s t} → A ≈ B → s ≈ t → k-lam A s ≈ k-lam B t
  lambdas e f = via (respect (λ p → S.lam p (stay _)) e) (respect (S.lam (stay _)) f)

  cancel-up : up a ≈ up b → a ≈ b
  cancel-up {a = a} {b} p = via (by-eq (sym (drop k-unit a)))
    (via (move (one k-unit) p) (by-eq (drop k-unit b)))

  unapply : at-fresh a ≈ at-fresh b → a ≈ b
  unapply p = cancel-up (observe bound p)

-- Recover carrier and both endpoints from the desired type.
read-type : claim A a x ≈ claim B b y → (A ≈ B) × (a ≈ b) × (x ≈ y)
read-type h with split h
... | p , q with split p | split q
... | d , _ | s , t = d , unapply s , unapply (cancel-up t)

-- The proof by itself still determines the carrier and left endpoint.
read-proof : proof A a ≈ proof B b → (A ≈ B) × (a ≈ b)
read-proof h with divide h
... | p , q = fst (split p) , unapply (fst (divide q))

write-proof : A ≈ B → a ≈ b → proof A a ≈ proof B b
write-proof e p = lambdas (respect (λ q → S.pi q S.sort) e)
  (lambdas (app-cong same (respect (S.ren free) p)) same)

-- Even the literal proof term, prior to any conversions, encodes
-- the literal carrier and source. The authenticated packet contains
-- additional metadata and is not reconstructed by this argument.
literal : proof A a ≡ proof B b → (A ≡ B) × (a ≡ b)
literal {a = a} {b = b} h with peel h
  where
  peel : ∀ {A B : KTm _} {l r : KTm (Lift _)} →
         k-lam (predicate A) (k-lam (k-app here l) here)
         ≡ k-lam (predicate B) (k-lam (k-app here r) here) → (A ≡ B) × (l ≡ r)
  peel refl = refl , refl
... | e , f = e , trans (sym (drop k-unit a)) (trans (cong (cut k-unit) f) (drop k-unit b))

-- One argument retains exactly the instantiated evidence type.
read-half : half A a p ≈ half B b q → k-app p a ≈ k-app q b
read-half {A = A} {a} {p} {B} {b} {q} e = fst (divide
  (via (back (once A a p)) (via e (once B b q))))

write-half : k-app p a ≈ k-app q b → half A a p ≈ half B b q
write-half {p = p} {a} {q} {b} {A} {B} e =
  via (once A a p) (via (lambdas e same) (back (once B b q)))

-- Two arguments retain exactly the incoming evidence.
read-run : run A a p x ≈ run B b q y → x ≈ y
read-run {A = A} {a} {p} {x} {B} {b} {q} {y} e =
  via (back (forward (twice A a p x))) (via e (forward (twice B b q y)))

write-run : x ≈ y → run A a p x ≈ run B b q y
write-run {x = x} {y} {A} {a} {p} {B} {b} {q} e =
  via (forward (twice A a p x)) (via e (back (forward (twice B b q y))))

-- Specialize this information calculation to the registered form.
-- Injectivity uses opacity of E at stock conversion.
private
  data Full {V : Set} : KTm V → Set where
    full : ∀ p a → Full (K.use p a k-unit)

  remains : K.use p a k-unit ↠ v → Full v
  remains stop = full _ _
  remains (step (S.app (S.app (S.app S.glob _) _) S.star) q) = remains q

  inside : K.use p a k-unit ↠ K.use q b k-unit → (p ↠ q) × (a ↠ b)
  inside stop = stop , stop
  inside (step (S.app (S.app (S.app S.glob f) x) S.star) r) with inside r
  ... | g , y = step f g , step x y

read-use : K.use p a k-unit ≈ K.use q b k-unit → (p ≈ q) × (a ≈ b)
read-use (meet _ h k) with remains h
... | full _ _ with inside h | inside k
... | f , u | g , v = meet _ f g , meet _ u v

stored : KTm V → KTm V → KTm V
stored p a = proof (k-app p k-unit) (K.use p a k-unit)

read-stored : stored p a ≈ stored q b → (p ≈ q) × (a ≈ b)
read-stored e = read-use (snd (read-proof e))

write-stored : p ≈ q → a ≈ b → stored p a ≈ stored q b
write-stored h k = write-proof (app-cong h same)
  (app-cong (app-cong (app-cong same h) k) same)

-- A variable predicate is a fully faithful one-argument observer.
-- A constant predicate forgets both carrier and source.
neutral : ∀ i → half A a (k-var i) ≈ half B b (k-var i) → a ≈ b
neutral i h = observe i (read-half h)

const : KTm V → KTm V → KTm V
const A T = k-lam A (up T)

constant : ∀ (A T a : KTm V) → k-app (const A T) a ≈ T
constant A T a = via (forward (step (S.beta (stay _) (stay a)) stop)) (by-eq (drop a T))

forgotten : ∀ (A a B b T : KTm V) → half A a (const A T) ≈ half B b (const B T)
forgotten A a B b T = write-half (via (constant A T a) (back (constant B T b)))
