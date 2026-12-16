{-# OPTIONS --safe --without-K #-}

-- An independent inversion envelope for the reference kernel syntax.
-- It has no slot, arity, public-expression, or source-typing premise.
-- Lambda domains and context formation are not revalidated. The
-- negative result therefore also applies with those checks present.
module Wall1.ReflectBackend where

open import Wall1.ReflectSyntax
import LawV2.GenericSubstitutionNaturality as G
import Wall1.SpecializeDiamond as S
import Wall1.CompositionSyntax as C
import Wall1.ConsumerSyntax as K
open S using (_≈_; _↠_; meet; stop; step)

private variable V : Set

infixr 6 _×_
_×_ : Set → Set → Set
A × B = Σ A (λ _ → B)

Lookup : Set → Set₁
Lookup V = V → KTm V → Set

add : Lookup V → KTm V → Lookup (Lift V)
add L A bound T = C.up A ≈ T
add L A (free x) T = Σ _ (λ B → L x B × (C.up B ≈ T))

-- E : (P : U → Sort 0) → P(*) → (x : U) → P(x)
family : KTm V
family = k-pi k-unit-ty (k-sort 0)

tail : KTm V → KTm V
tail p = k-pi (k-app p k-unit)
  (k-pi k-unit-ty (k-app (C.up (C.up p)) C.here))

signature : KTm V
signature = k-pi family (tail C.here)

-- The result of every head rule may be changed by stock conversion.
-- Other constructors are irrelevant in an inversion. The opaque
-- permission below over-approximates their possible types.
data Other {V : Set} : KTm V → Set where
  pi : ∀ {A B} → Other (k-pi A B)
  sigma : ∀ {A B} → Other (G.k-sigma A B)
  pair : ∀ {T a b} → Other (G.k-pair T a b)
  fst : ∀ {a} → Other (G.k-fst a)
  snd : ∀ {a} → Other (G.k-snd a)
  foreign : ∀ {i} → Other (k-global (suc i))

data Has {V : Set} (L : Lookup V) : KTm V → KTm V → Set where
  sort-of : ∀ {i T} → k-sort (suc i) ≈ T → Has L (k-sort i) T
  ref : ∀ {i A T} → L i A → A ≈ T → Has L (k-var i) T
  owner-of : ∀ {T} → k-sort 0 ≈ T → Has L k-unit-ty T
  point-of : ∀ {T} → k-unit-ty ≈ T → Has L k-unit T
  global-E : ∀ {T} → signature ≈ T → Has L (k-global 0) T
  fn : ∀ {A b B T} → Has (add L A) b B → k-pi A B ≈ T → Has L (k-lam A b) T
  app : ∀ {f a A B T} → Has L f (k-pi A B) → Has L a A →
        C.cut a B ≈ T → Has L (k-app f a) T
  other : ∀ {e T} → Other e → Has L e T

change : ∀ {L : Lookup V} {e A B} → Has L e A → A ≈ B → Has L e B
change (sort-of p) q = sort-of (S.via p q)
change (ref v p) q = ref v (S.via p q)
change (owner-of p) q = owner-of (S.via p q)
change (point-of p) q = point-of (S.via p q)
change (global-E p) q = global-E (S.via p q)
change (fn b p) q = fn b (S.via p q)
change (app f a p) q = app f a (S.via p q)
change (other v) q = other v

record Product (t : KTm V) : Set where
  constructor product
  field
    dom : KTm V
    cod : KTm (Lift V)
    eq : t ≡ k-pi dom cod

parts : ∀ {A : KTm V} {B t} → k-pi A B ↠ t →
        Σ (Product t) (λ p → (A ↠ Product.dom p) × (B ↠ Product.cod p))
parts stop = product _ _ refl , stop , stop
parts (step (S.pi p q) r) with parts r
... | u , a , b = u , step p a , step q b

split : ∀ {A C : KTm V} {B D} → k-pi A B ≈ k-pi C D → (A ≈ C) × (B ≈ D)
split (meet _ p q) with parts p | parts q
... | product _ _ refl , a , b | product _ _ refl , c , d = meet _ a c , meet _ b d

-- Peel an application using an independently known type of the head.
result : ∀ {A : KTm V} {B D E T x} → k-pi A B ≈ k-pi D E → C.cut x E ≈ T →
         (D ≈ A) × (C.cut x B ≈ T)
result {x = x} p q with split p
... | domain , codomain = S.back domain , S.via (S.move (C.one x) codomain) q

cancel : ∀ (p b t : KTm V) →
  C.cut t (subst (lift-sub (C.one b)) (k-app (C.up (C.up p)) C.here)) ≡ k-app p t
cancel p b t = cong (λ f → k-app f t) (trans
  (cong (C.cut t) (C.under (C.one b) (C.up p)))
  (trans (C.drop t (C.cut b (C.up p))) (C.drop b p)))

-- The two internal applications of the inferred motive are redexes.
-- The opaque global itself has no stock reduction.
use-inv : ∀ {L : Lookup V} {A b t T} →
  Has L (K.use (k-lam k-unit-ty A) b t) T →
  Has (add L k-unit-ty) A (k-sort 0) ×
  Has L b (C.cut k-unit A) × Has L t k-unit-ty × (C.cut t A ≈ T)
use-inv {A = A} {b} {t}
  (app (app (app (global-E p) (fn a u) q) m r) x s)
  with result {x = k-lam k-unit-ty A} p q
... | dom , first with split (S.via u dom) | result {x = b} first r
...   | _ , cod | method , second with result {x = t} second s
...     | arg , end = change a cod ,
    change m (S.via method (S.forward (step (S.beta (S.stay _) S.star) stop))) ,
    change x arg , S.via (S.back (S.forward (step (S.beta (S.stay A) (S.stay t)) stop)))
      (S.via (S.by-eq (sym (cancel (k-lam k-unit-ty A) b t))) end)
use-inv (app (app (app (global-E _) (other ()) _) _ _) _ _)
use-inv (app (app (app (other ()) _ _) _ _) _ _)
use-inv (app (app (other ()) _ _) _ _)
use-inv (app (other ()) _ _)
use-inv (other ())
