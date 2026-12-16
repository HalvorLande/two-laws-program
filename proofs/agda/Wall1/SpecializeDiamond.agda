{-# OPTIONS --safe --without-K #-}

module Wall1.SpecializeDiamond where

-- Stock beta and the two projections, with all globals opaque.
-- This proof is on raw production syntax. No termination assumption.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import LawV2.GenericSubstitutionNaturality
import Wall1.CompositionSyntax as C
import Wall1.ConsumerSyntax as K
import Wall1.ConsumerReplay as R

private variable
  V W : Set
  a b c d : KTm V

infix 4 _⇒_
data _⇒_ {V : Set} : KTm V → KTm V → Set where
  sort : ∀ {i} → k-sort i ⇒ k-sort i
  var : ∀ {x} → k-var x ⇒ k-var x
  glob : ∀ {g} → k-global g ⇒ k-global g
  unitTy : k-unit-ty ⇒ k-unit-ty
  star : k-unit ⇒ k-unit
  pi : ∀ {A B a b} → A ⇒ B → a ⇒ b → k-pi A a ⇒ k-pi B b
  sig : ∀ {A B a b} → A ⇒ B → a ⇒ b → k-sigma A a ⇒ k-sigma B b
  lam : ∀ {A B a b} → A ⇒ B → a ⇒ b → k-lam A a ⇒ k-lam B b
  app : ∀ {f g a b} → f ⇒ g → a ⇒ b → k-app f a ⇒ k-app g b
  pair : ∀ {A B a b u v} → A ⇒ B → a ⇒ b → u ⇒ v → k-pair A a u ⇒ k-pair B b v
  first : ∀ {a b} → a ⇒ b → k-fst a ⇒ k-fst b
  second : ∀ {a b} → a ⇒ b → k-snd a ⇒ k-snd b
  beta : ∀ {A t u a b} → t ⇒ u → a ⇒ b → k-app (k-lam A t) a ⇒ C.cut b u
  fstβ : ∀ {A a b u} → a ⇒ b → k-fst (k-pair A a u) ⇒ b
  sndβ : ∀ {A a b u} → a ⇒ b → k-snd (k-pair A u a) ⇒ b

stay : (t : KTm V) → t ⇒ t
stay (k-sort _) = sort
stay (k-var _) = var
stay (k-global _) = glob
stay k-unit-ty = unitTy
stay k-unit = star
stay (k-pi A t) = pi (stay A) (stay t)
stay (k-sigma A t) = sig (stay A) (stay t)
stay (k-lam A t) = lam (stay A) (stay t)
stay (k-app f a) = app (stay f) (stay a)
stay (k-pair A a b) = pair (stay A) (stay a) (stay b)
stay (k-fst p) = first (stay p)
stay (k-snd p) = second (stay p)

ren : (ρ : V → W) {t u : KTm V} → t ⇒ u → rename ρ t ⇒ rename ρ u
ren ρ sort = sort
ren ρ var = var
ren ρ glob = glob
ren ρ unitTy = unitTy
ren ρ star = star
ren ρ (pi p q) = pi (ren ρ p) (ren (lift-ren ρ) q)
ren ρ (sig p q) = sig (ren ρ p) (ren (lift-ren ρ) q)
ren ρ (lam p q) = lam (ren ρ p) (ren (lift-ren ρ) q)
ren ρ (app p q) = app (ren ρ p) (ren ρ q)
ren ρ (pair p q r) = pair (ren ρ p) (ren ρ q) (ren ρ r)
ren ρ (first p) = first (ren ρ p)
ren ρ (second p) = second (ren ρ p)
ren ρ (beta {u = u} {b = b} p q) rewrite C.cut-rename ρ b u = beta (ren (lift-ren ρ) p) (ren ρ q)
ren ρ (fstβ p) = fstβ (ren ρ p)
ren ρ (sndβ p) = sndβ (ren ρ p)

Pointwise : Sub V W → Sub V W → Set
Pointwise σ τ = ∀ x → σ x ⇒ τ x

lift : {σ τ : Sub V W} → Pointwise σ τ → Pointwise (lift-sub σ) (lift-sub τ)
lift h bound = var
lift h (free x) = ren free (h x)

plug : {σ τ : Sub V W} {t u : KTm V} → Pointwise σ τ → t ⇒ u → subst σ t ⇒ subst τ u
plug h sort = sort
plug h (var {x}) = h x
plug h glob = glob
plug h unitTy = unitTy
plug h star = star
plug h (pi p q) = pi (plug h p) (plug (lift h) q)
plug h (sig p q) = sig (plug h p) (plug (lift h) q)
plug h (lam p q) = lam (plug h p) (plug (lift h) q)
plug h (app p q) = app (plug h p) (plug h q)
plug h (pair p q r) = pair (plug h p) (plug h q) (plug h r)
plug h (first p) = first (plug h p)
plug h (second p) = second (plug h p)
plug {τ = τ} h (beta {u = u} {b = b} p q) rewrite C.cut-subst τ b u =
  beta (plug (lift h) p) (plug h q)
plug h (fstβ p) = fstβ (plug h p)
plug h (sndβ p) = sndβ (plug h p)

single : {s t : KTm (Lift V)} {a b : KTm V} → s ⇒ t → a ⇒ b → C.cut a s ⇒ C.cut b t
single {a = a} {b} p q = plug {σ = C.one a} {τ = C.one b} (λ { bound → q ; (free x) → var }) p

-- Look at the original head to decide whether to contract.
private
  hit : KTm V → KTm V → KTm V → KTm V
  hit (k-lam _ _) (k-lam _ b) x = C.cut x b
  hit _ f x = k-app f x

  left right : KTm V → KTm V → KTm V
  left (k-pair _ _ _) (k-pair _ a _) = a
  left _ p = k-fst p
  right (k-pair _ _ _) (k-pair _ _ b) = b
  right _ p = k-snd p

dev : KTm V → KTm V
dev (k-pi A t) = k-pi (dev A) (dev t)
dev (k-sigma A t) = k-sigma (dev A) (dev t)
dev (k-lam A t) = k-lam (dev A) (dev t)
dev (k-pair A a b) = k-pair (dev A) (dev a) (dev b)
dev (k-app f x) = hit f (dev f) (dev x)
dev (k-fst p) = left p (dev p)
dev (k-snd p) = right p (dev p)
dev t = t

private
  applied : {f g x y : KTm V} → f ⇒ g → g ⇒ dev f → x ⇒ y → k-app g x ⇒ hit f (dev f) y
  applied sort h q = app h q
  applied var h q = app h q
  applied glob h q = app h q
  applied unitTy h q = app h q
  applied star h q = app h q
  applied (pi _ _) h q = app h q
  applied (sig _ _) h q = app h q
  applied (lam _ _) (lam _ h) q = beta h q
  applied (app _ _) h q = app h q
  applied (pair _ _ _) h q = app h q
  applied (first _) h q = app h q
  applied (second _) h q = app h q
  applied (beta _ _) h q = app h q
  applied (fstβ _) h q = app h q
  applied (sndβ _) h q = app h q

  proj₁ : {a b : KTm V} → a ⇒ b → b ⇒ dev a → k-fst b ⇒ left a (dev a)
  proj₁ sort h = first h
  proj₁ var h = first h
  proj₁ glob h = first h
  proj₁ unitTy h = first h
  proj₁ star h = first h
  proj₁ (pi _ _) h = first h
  proj₁ (sig _ _) h = first h
  proj₁ (lam _ _) h = first h
  proj₁ (app _ _) h = first h
  proj₁ (pair _ _ _) (pair _ p _) = fstβ p
  proj₁ (first _) h = first h
  proj₁ (second _) h = first h
  proj₁ (beta _ _) h = first h
  proj₁ (fstβ _) h = first h
  proj₁ (sndβ _) h = first h

  proj₂ : {a b : KTm V} → a ⇒ b → b ⇒ dev a → k-snd b ⇒ right a (dev a)
  proj₂ sort h = second h
  proj₂ var h = second h
  proj₂ glob h = second h
  proj₂ unitTy h = second h
  proj₂ star h = second h
  proj₂ (pi _ _) h = second h
  proj₂ (sig _ _) h = second h
  proj₂ (lam _ _) h = second h
  proj₂ (app _ _) h = second h
  proj₂ (pair _ _ _) (pair _ _ p) = sndβ p
  proj₂ (first _) h = second h
  proj₂ (second _) h = second h
  proj₂ (beta _ _) h = second h
  proj₂ (fstβ _) h = second h
  proj₂ (sndβ _) h = second h

triangle : a ⇒ b → b ⇒ dev a
triangle sort = sort
triangle var = var
triangle glob = glob
triangle star = star
triangle unitTy = unitTy
triangle (pi p q) = pi (triangle p) (triangle q)
triangle (sig p q) = sig (triangle p) (triangle q)
triangle (lam p q) = lam (triangle p) (triangle q)
triangle (app p q) = applied p (triangle p) (triangle q)
triangle (pair p q r) = pair (triangle p) (triangle q) (triangle r)
triangle (first p) = proj₁ p (triangle p)
triangle (second p) = proj₂ p (triangle p)
triangle (beta p q) = single (triangle p) (triangle q)
triangle (fstβ p) = triangle p
triangle (sndβ p) = triangle p

infix 4 _↠_ _≈_
data _↠_ {V : Set} (t : KTm V) : KTm V → Set where
  stop : t ↠ t
  step : ∀ {u v} → t ⇒ u → u ↠ v → t ↠ v

then* : a ↠ b → b ↠ c → a ↠ c
then* stop q = q
then* (step p ps) q = step p (then* ps q)

record _≈_ {V : Set} (a b : KTm V) : Set where
  constructor meet
  field
    apex : KTm V
    l : a ↠ apex
    r : b ↠ apex

strip : a ⇒ b → a ↠ c → Σ _ (λ t → Σ (b ↠ t) (λ _ → c ⇒ t))
strip p stop = _ , stop , p
strip p (step q qs) with strip (triangle q) qs
... | t , bs , x = t , step (triangle p) bs , x

confluent : a ↠ b → a ↠ c → b ≈ c
confluent stop qs = meet _ qs stop
confluent (step p ps) qs with strip p qs
... | t , bs , x with confluent ps bs
...   | meet u y z = meet u y (step x z)

same : a ≈ a
same = meet _ stop stop

by-eq : a ≡ b → a ≈ b
by-eq refl = same

forward : a ↠ b → a ≈ b
forward p = meet _ p stop

back : a ≈ b → b ≈ a
back (meet _ p q) = meet _ q p

via : a ≈ b → b ≈ c → a ≈ c
via (meet x p q) (meet y u v) with confluent q u
... | meet t h k = meet t (then* p h) (then* v k)

under : {f : KTm V → KTm W} → (∀ {a b} → a ⇒ b → f a ⇒ f b) → ∀ {a b} → a ↠ b → f a ↠ f b
under h stop = stop
under h (step q qs) = step (h q) (under h qs)

respect : {f : KTm V → KTm W} → (∀ {a b} → a ⇒ b → f a ⇒ f b) → ∀ {a b} → a ≈ b → f a ≈ f b
respect h (meet x p q) = meet _ (under h p) (under h q)

move : (σ : Sub V W) {a b : KTm V} → a ≈ b → subst σ a ≈ subst σ b
move σ = respect (plug (λ x → stay (σ x)))

-- The closure here agrees with the existing small-step stock calculus.
bridge : (t : KTm (Lift V)) (x : KTm V) → C.cut x t ≡ subst (K.one x) t
bridge t x = subst-cong (λ { bound → refl ; (free _) → refl }) t

embed : K.Step K.stock a b → a ⇒ b
embed (K.beta {b = b} {a}) rewrite sym (bridge b a) = beta (stay _) (stay _)
embed K.fstβ = fstβ (stay _)
embed K.sndβ = sndβ (stay _)
embed (K.ap₁ p) = app (embed p) (stay _)
embed (K.ap₂ p) = app (stay _) (embed p)
embed (K.pi₁ p) = pi (embed p) (stay _)
embed (K.pi₂ p) = pi (stay _) (embed p)
embed (K.sum₁ p) = sig (embed p) (stay _)
embed (K.sum₂ p) = sig (stay _) (embed p)
embed (K.lam₁ p) = lam (embed p) (stay _)
embed (K.lam₂ p) = lam (stay _) (embed p)
embed (K.pair₀ p) = pair (embed p) (stay _) (stay _)
embed (K.pair₁ p) = pair (stay _) (embed p) (stay _)
embed (K.pair₂ p) = pair (stay _) (stay _) (embed p)
embed (K.pr₁ p) = first (embed p)
embed (K.pr₂ p) = second (embed p)

from-stock : K.Steps K.stock a b → a ↠ b
from-stock K.done = stop
from-stock (K.more p ps) = step (embed p) (from-stock ps)

private
  append : K.Steps K.stock a b → K.Steps K.stock b c → K.Steps K.stock a c
  append K.done q = q
  append (K.more p ps) q = K.more p (append ps q)

  inside : {f : KTm V → KTm W} →
    (∀ {a b} → K.Step K.stock a b → K.Step K.stock (f a) (f b)) →
    ∀ {a b} → K.Steps K.stock a b → K.Steps K.stock (f a) (f b)
  inside h K.done = K.done
  inside h (K.more p ps) = K.more (h p) (inside h ps)

sequential : a ⇒ b → K.Steps K.stock a b
sequential sort = K.done
sequential var = K.done
sequential glob = K.done
sequential unitTy = K.done
sequential star = K.done
sequential (pi p q) = append (inside K.pi₁ (sequential p)) (inside K.pi₂ (sequential q))
sequential (sig p q) = append (inside K.sum₁ (sequential p)) (inside K.sum₂ (sequential q))
sequential (lam p q) = append (inside K.lam₁ (sequential p)) (inside K.lam₂ (sequential q))
sequential (app p q) = append (inside K.ap₁ (sequential p)) (inside K.ap₂ (sequential q))
sequential (pair p q r) = append (inside K.pair₀ (sequential p))
  (append (inside K.pair₁ (sequential q)) (inside K.pair₂ (sequential r)))
sequential (first p) = inside K.pr₁ (sequential p)
sequential (second p) = inside K.pr₂ (sequential p)
sequential (beta {u = u} {b = b} p q) rewrite bridge u b = append (inside (λ s → K.ap₁ (K.lam₂ s)) (sequential p))
  (append (inside K.ap₂ (sequential q)) (K.more K.beta K.done))
sequential (fstβ p) = K.more K.fstβ (sequential p)
sequential (sndβ p) = K.more K.sndβ (sequential p)

to-stock : a ↠ b → K.Steps K.stock a b
to-stock stop = K.done
to-stock (step p ps) = append (sequential p) (to-stock ps)

Normal : KTm V → Set
Normal = R.Normal K.stock

unique : Normal a → Normal b → a ≈ b → a ≡ b
unique h k (meet x p q) = trans (R.stays h (to-stock p)) (sym (R.stays k (to-stock q)))
