{-# OPTIONS --safe --without-K #-}

module Wall1.SpecializeInert where

-- Variables, the Unit constructor and inert binary E trees can identify
-- subterms, but cannot expose a new stock redex. The opaque head E
-- has no stock contraction, even at the constructor.
open import LawV2.GenericSubstitutionNaturality
open import Wall1.SpecializeDiamond using (Normal)
import Wall1.ConsumerSyntax as K
import Wall1.CompositionSyntax as C

private variable
  V W : Set
  a b : KTm V
  σ : Sub V W

data Inert {V : Set} : KTm V → Set where
  name : ∀ x → Inert (k-var x)
  pt : Inert k-unit
  node : ∀ {a b} → Inert a → Inert b → Inert (K.use (k-lam k-unit-ty k-unit-ty) a b)

Quiet : Sub V W → Set
Quiet σ = ∀ x → Inert (σ x)

up : Quiet σ → Quiet (lift-sub σ)
up h bound = name _
up h (free x) = wk (h x)
  where
  wk : Inert a → Inert (rename free a)
  wk (name v) = name _
  wk pt = pt
  wk (node h g) = node (wk h) (wk g)

data Lambda {V : Set} : KTm V → Set where
  lam : ∀ A t → Lambda (k-lam A t)

data Pair {V : Set} : KTm V → Set where
  pair : ∀ A t u → Pair (k-pair A t u)

private
  not-lam : Inert a → Lambda a → K.Empty
  not-lam (name _) ()
  not-lam pt ()
  not-lam (node _ _) ()

  not-pair : Inert a → Pair a → K.Empty
  not-pair (name _) ()
  not-pair pt ()
  not-pair (node _ _) ()

  absurd : {A : Set} → K.Empty → A
  absurd ()

old-lambda : Quiet σ → (t : KTm _) → Lambda (subst σ t) → Lambda t
old-lambda h (k-var x) p = absurd (not-lam (h x) p)
old-lambda h (k-lam A t) p = lam A t
old-lambda h (k-sort _) ()
old-lambda h (k-global _) ()
old-lambda h (k-pi _ _) ()
old-lambda h (k-sigma _ _) ()
old-lambda h (k-app _ _) ()
old-lambda h (k-pair _ _ _) ()
old-lambda h (k-fst _) ()
old-lambda h (k-snd _) ()
old-lambda h (k-unit-ty) ()
old-lambda h (k-unit) ()

old-pair : Quiet σ → (t : KTm _) → Pair (subst σ t) → Pair t
old-pair h (k-var x) p = absurd (not-pair (h x) p)
old-pair h (k-pair A t u) p = pair A t u
old-pair h (k-sort _) ()
old-pair h (k-global _) ()
old-pair h (k-pi _ _) ()
old-pair h (k-sigma _ _) ()
old-pair h (k-app _ _) ()
old-pair h (k-lam _ _) ()
old-pair h (k-fst _) ()
old-pair h (k-snd _) ()
old-pair h (k-unit-ty) ()
old-pair h (k-unit) ()

private
  native : Inert a → Normal a
  native (name _) ()
  native pt ()
  native (node h g) (K.ap₁ (K.ap₁ (K.ap₁ ())))
  native (node h g) (K.ap₁ (K.ap₁ (K.ap₂ (K.lam₁ ()))))
  native (node h g) (K.ap₁ (K.ap₁ (K.ap₂ (K.lam₂ ()))))
  native (node h g) (K.ap₁ (K.ap₂ p)) = native h p
  native (node h g) (K.ap₂ p) = native g p

  no-lambda : Normal (k-app a b) → Lambda a → K.Empty
  no-lambda h (lam _ _) = h K.beta

  no-first : Normal (k-fst a) → Pair a → K.Empty
  no-first h (pair _ _ _) = h K.fstβ

  no-second : Normal (k-snd a) → Pair a → K.Empty
  no-second h (pair _ _ _) = h K.sndβ

  build : Normal a → Normal b → (Lambda a → K.Empty) → Normal (k-app a b)
  build f g q K.beta = q (lam _ _)
  build f g q (K.ap₁ s) = f s
  build f g q (K.ap₂ s) = g s

  left : Normal a → (Pair a → K.Empty) → Normal (k-fst a)
  left h q K.fstβ = q (pair _ _ _)
  left h q (K.pr₁ s) = h s

  right : Normal a → (Pair a → K.Empty) → Normal (k-snd a)
  right h q K.sndβ = q (pair _ _ _)
  right h q (K.pr₂ s) = h s

preserve : Quiet σ → (t : KTm _) → Normal t → Normal (subst σ t)
preserve h (k-var x) n = native (h x)
preserve h (k-sort _) n ()
preserve h (k-global _) n ()
preserve h k-unit-ty n ()
preserve h k-unit n ()
preserve h (k-pi A t) n (K.pi₁ q) = preserve h A (λ s → n (K.pi₁ s)) q
preserve h (k-pi A t) n (K.pi₂ q) = preserve (up h) t (λ s → n (K.pi₂ s)) q
preserve h (k-sigma A t) n (K.sum₁ q) = preserve h A (λ s → n (K.sum₁ s)) q
preserve h (k-sigma A t) n (K.sum₂ q) = preserve (up h) t (λ s → n (K.sum₂ s)) q
preserve h (k-lam A t) n (K.lam₁ q) = preserve h A (λ s → n (K.lam₁ s)) q
preserve h (k-lam A t) n (K.lam₂ q) = preserve (up h) t (λ s → n (K.lam₂ s)) q
preserve h (k-pair A a b) n (K.pair₀ q) = preserve h A (λ s → n (K.pair₀ s)) q
preserve h (k-pair A a b) n (K.pair₁ q) = preserve h a (λ s → n (K.pair₁ s)) q
preserve h (k-pair A a b) n (K.pair₂ q) = preserve h b (λ s → n (K.pair₂ s)) q
preserve h (k-app a b) n = build (preserve h a (λ s → n (K.ap₁ s)))
  (preserve h b (λ s → n (K.ap₂ s))) (λ p → no-lambda n (old-lambda h a p))
preserve h (k-fst a) n = left (preserve h a (λ s → n (K.pr₁ s))) (λ p → no-first n (old-pair h a p))
preserve h (k-snd a) n = right (preserve h a (λ s → n (K.pr₂ s))) (λ p → no-second n (old-pair h a p))

point : (t : KTm (Lift V)) → Normal t → Normal (C.cut k-unit t)
point = preserve {σ = C.one k-unit} (λ { bound → pt ; (free x) → name x })

inert-normal : Inert a → Normal a
inert-normal = native
